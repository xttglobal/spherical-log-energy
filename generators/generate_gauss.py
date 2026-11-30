"""Isolate the 96 Gauss-Legendre nodes used by the sector checker and write GaussData.lean,
GaussWeightData.lean and GaussPi.lean.

The generated dyadics are witnesses. GaussianNodes.lean checks signs using
integer arithmetic and identifies the polynomial with mathlib's shifted Legendre.
"""
from fractions import Fraction
from math import comb, factorial, isqrt
from pathlib import Path
import argparse
import hashlib

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
SOURCE = HERE / "c07_nodes.hex"
HEADER = """/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
"""
PRECISION = 384
D = 1 << PRECISION
COEFF = [(-1)**k * comb(96, k) * comb(96+k, 96) for k in range(97)]


def sign_at(z):
    value = COEFF[-1]
    for j in range(1, 97):
        value = value*z + (COEFF[96-j] << (PRECISION*j))
    return (value > 0) - (value < 0)


def num(x):
    return str(x.numerator) if x.denominator == 1 else f"({x.numerator}/{x.denominator})"


def pi_bounds():
    """Enclose 70 successive half-angle square roots by dyadic rationals."""
    unit = 2**350
    lo = hi = 0
    lower, upper = [], []
    for _ in range(70):
        lo = isqrt((2*unit+lo)*unit)
        hi = isqrt((2*unit+hi)*unit)+1
        lower.append(num(Fraction(lo, unit)))
        upper.append(num(Fraction(hi, unit)))
    lower_terms = ",\n    ".join(lower)
    upper_terms = ",\n    ".join(upper)
    return f"""-- Iterated-square-root witnesses for the quadrature angles.
import Mathlib.Analysis.Real.Pi.Bounds

namespace SphericalLogEnergy.Gauss
open Real

set_option maxHeartbeats 0 in
theorem pi_lower_40 : (3.1415926535897932384626433832795028841971 : ℝ) < π := by
  pi_lower_bound [{upper_terms}]

set_option maxHeartbeats 0 in
theorem pi_upper_40 : π < (3.1415926535897932384626433832795028841972 : ℝ) := by
  pi_upper_bound [{lower_terms}]

end SphericalLogEnergy.Gauss
"""


def main():
    data = SOURCE.read_bytes()
    if hashlib.sha256(data).hexdigest() != "26cdd7fb4385fbdc8c50d43750e2efaeec9634b37a7435527609c3725d4f88a1":
        raise ValueError("unexpected quadrature source digest")
    rows = []
    for row in data.decode().splitlines():
        floats = row.split()
        if len(floats) != 52:
            raise ValueError("wrong Gauss row length")
        xlo, xhi, wlo, whi = (Fraction(float.fromhex(v)) for v in floats[:4])
        lo, hi = (int((x+1)*D/2) for x in (xlo, xhi))
        s = sign_at(lo)
        if s*sign_at(hi) != -1:
            raise ValueError("invalid source node bracket")
        while hi-lo > 1:
            mid = (lo+hi)//2
            if sign_at(mid) == s:
                lo = mid
            else:
                hi = mid
        rows.append(f"  ⟨{lo}, {num(xlo)}, {num(xhi)}, {num(wlo)}, {num(whi)}⟩")
    if len(rows) != 96:
        raise ValueError("expected 96 nodes")
    output = """-- Generated from c07_nodes.hex, SHA-256 %s.
import Mathlib.Data.Rat.Defs

namespace SphericalLogEnergy.Gauss

structure NodeData where
  shiftedNumerator : ℤ
  nodeLo : ℚ
  nodeHi : ℚ
  weightLo : ℚ
  weightHi : ℚ
  deriving Inhabited

def data : Array NodeData := #[\n%s\n]

end SphericalLogEnergy.Gauss
""" % (hashlib.sha256(data).hexdigest(), ",\n".join(rows))
    scale = factorial(96)
    trace = [sum(COEFF[j] * (scale // (j-k)) for j in range(k+1,97)) for k in range(96)]
    trace_data = """-- Integer coefficients of 96! times the integrated divided difference.
-- GaussDivided.lean verifies every entry from the Legendre coefficients.
import Mathlib.Data.Int.Basic

namespace SphericalLogEnergy.Gauss

def traceNumerators : Array ℤ := #[\n%s\n]

end SphericalLogEnergy.Gauss
""" % ",\n".join("  " + str(x) for x in trace)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true",
                        help="compare with the Lean files instead of writing them")
    check = parser.parse_args().check
    for name, content in (("GaussData.lean", output), ("GaussWeightData.lean", trace_data),
                          ("GaussPi.lean", pi_bounds())):
        target = ROOT / name
        content = HEADER + content
        if check:
            if target.read_text(encoding="utf-8") != content:
                raise SystemExit(f"generated {name} differs")
        else:
            target.write_text(content, encoding="utf-8")


if __name__ == "__main__":
    main()

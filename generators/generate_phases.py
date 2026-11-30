"""Generate the quadrature-phase witnesses in PhaseData.lean from the 96-node table."""

import argparse
from fractions import Fraction
from hashlib import sha256
from math import factorial
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
ARCHIVE = HERE / "c07_nodes.hex"
HEADER = """/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
"""
DIGEST = "26cdd7fb4385fbdc8c50d43750e2efaeec9634b37a7435527609c3725d4f88a1"
SCALE = 2**120
PI_MID = Fraction("3.14159265358979323846264338327950288419715")


def rat(q):
    return str(q.numerator) if q.denominator == 1 else f"({q.numerator}/{q.denominator})"


def multiply(a, b):
    x, y = a
    s, t = b
    return (x*s-y*t)//SCALE, (x*t+y*s)//SCALE


def phase_data():
    source = ARCHIVE.read_bytes()
    if sha256(source).hexdigest() != DIGEST:
        raise ValueError("unexpected phase source digest")
    numerators = list(map(int, re.findall(r"^  ⟨(\d+),", (ROOT/"GaussData.lean").read_text(encoding="utf-8"), re.M)))
    if len(numerators) != 96:
        raise ValueError("expected 96 isolated roots")
    rows = []
    for i, (z, row) in enumerate(zip(numerators, source.decode().splitlines(), strict=True)):
        args = [Fraction(float.fromhex(v)) for v in row.split()]
        if len(args) != 52:
            raise ValueError("expected 52 endpoints per row")
        angle = (SCALE*PI_MID*(2*Fraction(z, 2**384)-1))//64
        q = Fraction(angle, SCALE)
        terms = [q**k / factorial(k) for k in range(32)]
        x = (SCALE*sum(terms[::4])-SCALE*sum(terms[2::4]))//1
        y = (SCALE*sum(terms[1::4])-SCALE*sum(terms[3::4]))//1
        b = (x,y)
        error = 8
        for _ in range(6):
            b = multiply(b,b)
            error = 3*error+2
        p = (SCALE,0)
        power_error = 0
        targets = []
        for k in range(12):
            p = multiply(p,b)
            power_error = 2*power_error+error+2
            rl,rh = args[4+2*k:6+2*k]
            il,ih = args[28+2*k:30+2*k]
            if not (rl*SCALE <= p[0]-power_error <= p[0]+power_error <= rh*SCALE and
                    il*SCALE <= p[1]-power_error <= p[1]+power_error <= ih*SCALE):
                raise ValueError(f"insufficient precision at node {i}, harmonic {k+1}")
            targets.append(f"⟨{rat(rl)}, {rat(rh)}, {rat(il)}, {rat(ih)}⟩")
        rows.append(f"  ⟨{angle}, ⟨{x}, {y}⟩, #[\n    " + ",\n    ".join(targets) + "]⟩")
    return HEADER + """-- Generated from the same c07_nodes.hex as GaussData.lean.
import PhaseRounding

namespace SphericalLogEnergy.Gauss

structure PhaseBox where
  reLo : ℚ
  reHi : ℚ
  imLo : ℚ
  imHi : ℚ
  deriving Inhabited

structure PhaseRow where
  angle : ℤ
  center : GridComplex
  bounds : Array PhaseBox
  deriving Inhabited

set_option maxRecDepth 32768 in
def phaseRows : Array PhaseRow := #[\n%s\n]

end SphericalLogEnergy.Gauss
""" % ",\n".join(rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true",
                        help="compare with the Lean file instead of writing it")
    out = phase_data()
    target = ROOT / "PhaseData.lean"
    if parser.parse_args().check:
        if target.read_text(encoding="utf-8") != out:
            raise SystemExit("generated phase data differ")
    else:
        target.write_text(out, encoding="utf-8")

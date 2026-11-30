"""Copy the binary64 enclosure endpoints of the constants in constants.hpp into SectorConstantData.lean."""

import argparse
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
SOURCE = ROOT / "certificate/inputs/constants.hpp"
DIGEST = "defc628d802b35803d19c72f61e27614a266db0e3a460c42a6fbc2f545e897df"
HEADER = """/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
"""


def endpoints(pair):
    values = [Fraction(float.fromhex(x)) for x in pair.split(",")]
    if len(values) != 2 or values[0] > values[1]:
        raise ValueError(pair)
    return "⟨" + ", ".join(f"({x.numerator}/{x.denominator})" for x in values) + "⟩"


def source():
    text = SOURCE.read_bytes()
    if sha256(text).hexdigest() != DIGEST:
        raise ValueError("unexpected constants.hpp digest")
    fields = ["alpha","beta","sector_gamma","C","pi","d2","r2","sigma2"]
    result = ["-- Generated from the c07 constants.hpp by generate_constants.py.",
              "import Mathlib.Data.Rat.Defs", "namespace SphericalLogEnergy.Sector.Archive","",
              "structure Endpoints where", "  lo : ℚ", "  hi : ℚ", "  deriving Inhabited",""]
    for name in fields:
        match = re.search(r"const I " + name + r"=\{([^}]+)\};", text.decode())
        result.append(f"def {name}Bounds : Endpoints := {endpoints(match[1])}")
    for name,count in [("cc",13),("sc",9),("harmonic",12)]:
        match = re.search(r"std::array<I," + str(count) + r"> " + name + r"=\{(.+)\};", text.decode())
        data = re.findall(r"I\{([^}]+)\}", match[1])
        if len(data) != count:
            raise ValueError(name)
        result.extend(["", f"def {name}Bounds : Array Endpoints := #[",
                       ",\n".join("  " + endpoints(p) for p in data), "]"])
    result.extend(["","end SphericalLogEnergy.Sector.Archive",""])
    return HEADER + "\n".join(result)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true",
                        help="compare with the Lean file instead of writing it")
    out = ROOT / "SectorConstantData.lean"
    contents = source()
    if parser.parse_args().check:
        if out.read_text(encoding="utf-8") != contents:
            raise SystemExit("generated constants differ")
    else:
        out.write_text(contents, encoding="utf-8")

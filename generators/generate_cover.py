"""Translate the subdivision in certificate/cover/cover.steps into ArchivedPartition.lean."""

from __future__ import annotations

import argparse
import hashlib
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path


SOURCE_SHA256 = "e13a393a51c7a434beda4d88356e25d8c44772839cc24beb46f63276a4f93f63"
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
HEADER = """/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
"""


def rational(token: str) -> Fraction:
    # Hex binary64 literals in the cover are exact dyadic rationals.
    return Fraction.from_float(float.fromhex(token))


def literal(x: Fraction) -> str:
    return str(x.numerator) if x.denominator == 1 else f"({x.numerator}/{x.denominator})"


def box_term(box: tuple[Fraction, ...]) -> str:
    return "⟨" + ",".join(map(literal, box)) + "⟩"


@dataclass
class Node:
    line: int
    kind: str
    box: tuple[Fraction, ...]
    axis: int
    cut: Fraction
    children: tuple[Node, ...]
    size: int


def generate(source: Path) -> str:
    data = source.read_bytes()
    if hashlib.sha256(data).hexdigest() != SOURCE_SHA256:
        raise ValueError("unexpected cover.steps digest")
    rows = iter(enumerate(data.decode("ascii").splitlines(), 1))
    counts = Counter()

    def parse(expected=None):
        line, row = next(rows)
        kind, *fields = row.split()
        box = tuple(map(rational, fields[:6]))
        cut, axis = rational(fields[6]), int(fields[7])
        counts[kind] += 1
        if expected is not None and box != expected:
            raise ValueError(f"inconsistent child box at line {line}")
        children = ()
        if kind == "S":
            lo, hi = 2 * axis, 2 * axis + 1
            if not box[lo] < cut < box[hi]:
                raise ValueError(f"noninterior cut at line {line}")
            children = (parse(box[:hi] + (cut,) + box[hi+1:]),
                        parse(box[:lo] + (cut,) + box[lo+1:]))
        return Node(line, kind, box, axis, cut, children, 1 + sum(n.size for n in children))

    root = parse()
    if next(rows, None) or counts != dict(S=8668, P=1779, L=4, V=51, M=628, Q=6036, T=171):
        raise ValueError("unexpected terminal inventory")

    chunks = [HEADER + """-- Generated from the fixed package-A cover by generate_cover.py.
import SectorCover

namespace SphericalLogEnergy.Sector.Archive

set_option maxRecDepth 65536
set_option maxHeartbeats 0
"""]

    def term(n):
        if n.kind == "P":
            return ".excluded"
        if n.kind == "L":
            return ".localRef"
        if n.kind == "S":
            l, r = n.children
            return f"(.split .{'dmw'[n.axis]} {literal(n.cut)}\n{term(l)}\n{term(r)})"
        return f"(.numeric {n.line} {box_term(n.box)})"

    def emit(n):
        name = f"branch{n.line}"
        if n.size <= 160:
            body = term(n)
            proof = "by decide +kernel"
        else:
            left, right = map(emit, n.children)
            body = f".split .{'dmw'[n.axis]} {literal(n.cut)} {left} {right}"
            proof = f"by exact Bool.and_eq_true_iff.mpr ⟨{left}_ok, {right}_ok⟩"
        chunks.append(f"def {name} : Tree := {body}\n")
        chunks.append(f"theorem {name}_ok : {name}.check {box_term(n.box)} = true := {proof}\n")
        return name

    emit(root)
    chunks.append("""/-- Every admissible sector belongs to the local reference neighborhood or
to one of the numerical rectangles identified by its original archive line. -/
theorem cover {d m w : ℝ} (ha : Admissible d m w) :
    localBox.Contains d m w ∨ ∃ line box, branch1.HasNumeric line box ∧ box.Contains d m w :=
  branch1.cover rootBox branch1_ok (root_contains ha) ha

end SphericalLogEnergy.Sector.Archive
""")
    return "\n".join(chunks)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, nargs="?",
                        default=ROOT / "certificate/cover/cover.steps")
    parser.add_argument("--check", action="store_true",
                        help="compare with the Lean file instead of writing it")
    args = parser.parse_args()
    contents = generate(args.source)
    target = ROOT / "ArchivedPartition.lean"
    if args.check:
        if target.read_text(encoding="utf-8") != contents:
            raise SystemExit("generated cover differs")
    else:
        target.write_text(contents, encoding="utf-8")

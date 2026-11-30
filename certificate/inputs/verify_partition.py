"""Replay the exact subdivision tree and check its geometric and local leaves.

Positive numerical leaves are counted here, but their lower bounds require the
separate C++ bound replay. This checker alone does not prove the sector
inequality.
"""
import argparse
from collections import Counter
from fractions import Fraction
import json
from pathlib import Path

import mpmath as mp

iv = mp.iv
iv.dps = 60

NUMERICAL_KINDS = ("V", "M", "Q", "T")
THRESHOLD = Fraction(1, 10**10)


class PartitionError(Exception):
    """Raised when the cover fails one of the checks."""


def require(condition, message):
    if not condition:
        raise PartitionError(message)


def exact(text):
    """Read a hexadecimal binary64 literal as an exact dyadic rational."""
    return Fraction.from_float(float.fromhex(text))


def ball(q):
    """Return an interval enclosing the rational q."""
    return iv.mpf(q.numerator) / q.denominator


def interval(lo, hi):
    """Return an interval enclosing [lo, hi] for rationals lo <= hi."""
    return iv.mpf([ball(lo).a, ball(hi).b])


def read_boxes(path):
    return [tuple(exact(x) for x in line.split())
            for line in path.read_text().splitlines() if line.strip()]


def check(prefix, previous=None):
    prefix = Path(prefix)
    report = json.loads(prefix.with_suffix(".json").read_text())
    require(report["status"] != "RUNNING", "the search report is not final")
    roots = read_boxes(prefix.with_suffix(".roots"))
    stack = list(roots)
    counts = Counter()

    sigma2 = 1 / iv.pi                      # sigma^2
    R2 = 2 / (3 * iv.sqrt(3))               # R^2
    refd = iv.sqrt(2 / iv.sqrt(3)) / 2      # d_*
    refw = iv.pi / 6
    radius = ball(Fraction.from_float(0.0005))
    T = iv.mpf(111) / 100
    require((iv.sqrt(R2) * iv.cos(T)).b < (iv.sqrt(sigma2) / 2).a,
            "R cos(1.11) < sigma/2 not verified")

    ancestry = bool(report["full_domain_start"])
    if ancestry:
        require(len(roots) == 1, "expected exactly one root box")
        root = roots[0]
        require(ball(root[0]).b <= (iv.sqrt(sigma2) / 2).a,
                "root box does not reach down to d = sigma/2")
        require(ball(root[1]).a >= iv.sqrt(R2).b,
                "root box does not reach up to d = R")
        require(root[2] == root[4] == 0 and ball(root[3]).a >= T.b and ball(root[5]).a >= T.b,
                "root box does not contain [0, 1.11] in m and w")
    elif previous is not None:
        require(roots == read_boxes(Path(previous).with_suffix(".boxes")),
                "root boxes differ from the pending boxes of the previous checkpoint")
        prior = json.loads(Path(previous).with_suffix(".partition.json").read_text())
        require(prior["status"] == "PASS_PARTITION", "the previous checkpoint did not pass")
        ancestry = prior["rooted_at_full_domain"]

    steps = prefix.with_suffix(".steps").read_text().splitlines()
    for number, line in enumerate(steps, 1):
        fields = line.split()
        require(len(fields) == 9, f"row {number}: expected 9 fields, found {len(fields)}")
        kind = fields[0]
        box = tuple(exact(x) for x in fields[1:7])
        evidence = exact(fields[7])
        axis = int(fields[8])
        require(stack and stack.pop() == box,
                f"row {number}: partition order or coordinates differ")
        require(all(box[2 * j] < box[2 * j + 1] for j in range(3)),
                f"row {number}: degenerate box")
        counts[kind] += 1

        if kind == "S":
            require(0 <= axis < 3 and box[2 * axis] < evidence < box[2 * axis + 1],
                    f"row {number}: split point not interior to the box")
            left = list(box)
            right = list(box)
            left[2 * axis + 1] = evidence
            right[2 * axis] = evidence
            stack.extend((tuple(right), tuple(left)))

        elif kind == "P":
            d, m, w = (interval(box[2 * j], box[2 * j + 1]) for j in range(3))
            total = m + w
            # m + w > 1.11
            excluded = total.a > T.b
            if not excluded:
                # d > R cos(m + w)
                theta = iv.mpf([total.a, min(total.b, T.b)])
                excluded = (d * d - R2 * iv.cos(theta) ** 2).a > 0
            if not excluded:
                # d^2 < (sigma^2 / 2)(1 + sin(m - w))
                excluded = (d * d - sigma2 * (1 + iv.sin(m - w)) / 2).b < 0
            require(excluded, f"row {number}: geometric exclusion not verified")

        elif kind == "L":
            for j, ref in enumerate((refd, iv.mpf(0), refw)):
                inside = (ball(box[2 * j]).a >= (ref - radius).b
                          and ball(box[2 * j + 1]).b <= (ref + radius).a)
                require(inside, f"row {number}: local leaf not contained in coordinate {j}")

        else:
            require(kind in NUMERICAL_KINDS, f"row {number}: unknown row kind {kind!r}")
            require(evidence > THRESHOLD, f"row {number}: recorded bound not above 1e-10")

    pending = read_boxes(prefix.with_suffix(".boxes"))
    require(stack == pending, "the pending boxes differ from the unprocessed part of the tree")
    require(sum(counts.values()) == report["examined"],
            "row count differs from the search report")
    require(counts["P"] == report["pruned"] and counts["L"] == report["local_leaves"],
            "exclusion or local-leaf count differs from the search report")
    require(sum(counts[k] for k in NUMERICAL_KINDS) == report["proved_finite_function"],
            "numerical-leaf count differs from the search report")
    require(len(stack) == report["pending"], "pending count differs from the search report")

    out = dict(status="PASS_PARTITION", rooted_at_full_domain=ancestry,
               complete=ancestry and not stack, counts=dict(counts), pending=len(stack),
               numerical_bounds_replayed=False,
               scope="exact partition, geometric exclusions and local containment only")
    prefix.with_suffix(".partition.json").write_text(json.dumps(out, indent=2) + "\n")
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prefix", help="common path prefix of the .json, .roots, .steps and .boxes files")
    parser.add_argument("--previous", help="prefix of the checkpoint the search resumed from")
    args = parser.parse_args()
    try:
        result = check(args.prefix, args.previous)
    except PartitionError as error:
        raise SystemExit(f"FAIL_PARTITION: {error}")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()

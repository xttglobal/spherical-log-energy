#!/usr/bin/env python3
"""Verify the frozen partition and replay its numerical lower bounds."""

import argparse
from decimal import Decimal
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
INPUTS = HERE / "inputs"
COVER = HERE / "cover"
COUNTS = {"S": 8668, "P": 1779, "L": 4, "V": 51, "M": 628, "Q": 6036, "T": 171}
NUMERICAL_KINDS = "VMQT"
THRESHOLD = Decimal("1e-10")


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def read_json(path):
    return json.loads(path.read_text(), parse_float=Decimal)


def verify_hashes():
    for line in (HERE / "SHA256SUMS").read_text().splitlines():
        expected, relative = line.split(maxsplit=1)
        actual = hashlib.sha256((HERE / relative).read_bytes()).hexdigest()
        require(actual == expected, f"SHA-256 mismatch: {relative}")


def verify_partition(directory):
    for suffix in ("boxes", "json", "roots", "steps"):
        name = f"cover.{suffix}"
        shutil.copyfile(COVER / name, directory / name)
    subprocess.run(
        [sys.executable, "-E", str(INPUTS / "verify_partition.py"), str(directory / "cover")],
        check=True,
        stdout=subprocess.DEVNULL,
    )
    partition = read_json(directory / "cover.partition.json")
    require(partition["status"] == "PASS_PARTITION", "Partition replay failed")
    require(partition["rooted_at_full_domain"] and partition["complete"], "Incomplete partition")
    require(partition["pending"] == 0 and partition["counts"] == COUNTS, "Unexpected partition counts")
    return partition


def smoke_steps(source, destination):
    """Select the first leaf of each kind and the leaf with the smallest recorded numerical bound."""
    first = {}
    smallest = None
    for line in source.read_text().splitlines(keepends=True):
        kind = line[0]
        if kind != "S":
            first.setdefault(kind, line)
        if kind in NUMERICAL_KINDS:
            evidence = float.fromhex(line.split()[7])
            if smallest is None or evidence < smallest[0]:
                smallest = (evidence, line)
    selected = list(first.values())
    require(set(first) == set(COUNTS) - {"S"} and smallest is not None, "Missing smoke-check leaves")
    if smallest[1] not in selected:
        selected.append(smallest[1])
    destination.write_text("".join(selected))
    return len(selected), sum(line[0] in NUMERICAL_KINDS for line in selected)


def replay(directory, smoke):
    engine = directory / "engine"
    compiler = os.environ.get("CXX", "g++")
    subprocess.run(
        [compiler, "-O2", "-std=c++17", "-fno-fast-math", "-ffp-contract=off",
         str(INPUTS / "sector_bounds.cpp"), "-lflint", "-lmpfr", "-lgmp", "-o", str(engine)],
        check=True,
    )
    steps = directory / "cover.steps"
    rows = sum(COUNTS.values())
    positive = sum(COUNTS[kind] for kind in NUMERICAL_KINDS)
    if smoke:
        smoke_file = directory / "smoke.steps"
        rows, positive = smoke_steps(steps, smoke_file)
        steps = smoke_file
    output = directory / "replay.json"
    subprocess.run([str(engine), "replay", str(steps), str(output)], check=True, stdout=sys.stderr)
    result = read_json(output)
    require(result["status"] == "PASS_NUMERICAL_LEAVES", "Numerical replay failed")
    require(result["rows"] == rows and result["positive_leaves"] == positive, "Unexpected replay counts")
    minimum = Decimal(result["minimum_replayed_lower"])
    require(minimum.is_finite() and minimum > THRESHOLD, "Replayed lower bound falls short of threshold")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--partition-only", action="store_true", help="run just the structural partition check")
    mode.add_argument("--smoke", action="store_true", help="check the partition and a sample of interval leaves")
    args = parser.parse_args()
    verify_hashes()
    with tempfile.TemporaryDirectory(prefix="spherical-sector-") as scratch:
        directory = Path(scratch)
        partition = verify_partition(directory)
        if args.partition_only:
            print(json.dumps(partition, indent=2))
            return
        result = replay(directory, args.smoke)
    print(json.dumps({
        "status": "PASS_SMOKE" if args.smoke else "PASS_FULL_REPLAY",
        "partition": partition,
        "numerical_replay": result,
        "required_strict_lower_bound": THRESHOLD,
    }, indent=2, default=float))


if __name__ == "__main__":
    main()

# Replaying the interval certificate

The Lean theorem `SphericalLogEnergy.physical_results_of_numeric_tree` derives Theorems A, B and C from one premise, `OriginalNumericalCertificate`: on every numerical leaf of the archived cover, the finite 96-node sector action exceeds `1/10000000000` at every point of the closed box. This folder contains the C++ interval checker that verifies the premise on all 6,886 numerical leaves, its inputs and the cover. The Lean project kernel-checks 152 of these leaves. The other 6,734 rest on this checker alone.

## Requirements

- Python 3 with `mpmath` (`python3 -m pip install mpmath`).
- A C++17 compiler with IEEE 754 binary64 arithmetic. The driver uses `g++`; set `CXX` to use another compiler.
- Development headers and libraries for FLINT 3 (which includes Arb), MPFR and GMP.

## Commands

Run these from this directory.

```sh
sha256sum -c SHA256SUMS
python3 replay.py --partition-only   # exact subdivision, geometric exclusions, local containment
python3 replay.py --smoke            # the above, then build the checker and replay 7 sample rows
python3 replay.py                    # the above, then replay all 17,337 rows
```

Each mode first checks every file against `SHA256SUMS`. It writes its outputs and the compiled checker to a temporary directory and leaves the files in this folder unchanged. The full mode runs on one core and can take tens of minutes. It passes when it prints `PASS_FULL_REPLAY` with exactly 17,337 rows, exactly 6,886 positive leaves and a minimum lower bound strictly above `1e-10`. A different platform or library version may change the minimum slightly.

The same steps by hand, with outputs in a scratch directory:

```sh
S=$(mktemp -d)
cp cover/cover.boxes cover/cover.json cover/cover.roots cover/cover.steps "$S"/
python3 inputs/verify_partition.py "$S"/cover          # writes "$S"/cover.partition.json
g++ -O2 -std=c++17 -fno-fast-math -ffp-contract=off inputs/sector_bounds.cpp \
    -lflint -lmpfr -lgmp -o "$S"/engine
"$S"/engine replay cover/cover.steps "$S"/cover.replay.json
```

Compare the two outputs with `cover/cover.partition.json` and `cover/cover.replay.json`. The compiler flags are those recorded in `cover/replay-provenance.json`, together with the search command that produced the cover.

## Files

| Path | Bytes | Content |
| --- | ---: | --- |
| `inputs/sector_bounds.cpp` | 14,611 | Checker: the finite action, its interval jets and the `replay` mode |
| `inputs/interval_jet.hpp` | 5,410 | Outward-rounded binary64 interval and jet arithmetic |
| `inputs/constants.hpp` | 2,239 | Enclosed calibration constants |
| `inputs/verify_partition.py` | 6,621 | Exact replay of the subdivision tree, geometric exclusions and local containment |
| `cover/cover.roots` | 98 | Root box: the full admissible parameter domain |
| `cover/cover.steps` | 2,540,404 | 17,337 rows with exact binary64 endpoints in hexadecimal |
| `cover/cover.json` | 181 | Final report of the search that produced the cover: counts and run time |
| `cover/cover.boxes` | 0 | Pending boxes at termination (none) |
| `cover/cover.partition.json` | 335 | Recorded partition result |
| `cover/cover.replay.json` | 119 | Recorded full numerical replay |
| `cover/verification.json` | 822 | Partition and numerical replay results combined |
| `cover/replay-provenance.json` | 405 | Build, search and replay commands for the cover |
| `replay.py` | 4,653 | Driver for the three modes above |
| `SHA256SUMS` | 1,064 | Digests of all files above except `replay.py` |

The cover has 8,668 splits (`S`), 1,779 geometric exclusions (`P`), four leaves inside the reference box (`L`) and 6,886 numerical leaves. The numerical leaves use direct interval evaluation (`V`, 51), first derivatives (`M`, 628), interval Hessians (`Q`, 6,036) or Hessian bounds from third derivatives (`T`, 171). No box is pending. On each numerical leaf the checker recomputes the bound from the box and its method, independently of the value recorded by the search.

## Recorded results

- Full replay (archived, `cover/cover.replay.json`): `PASS_NUMERICAL_LEAVES`, 17,337 rows, 6,886 positive leaves, minimum lower bound `1.8039872875022064e-10`.
- Full replay of this repository (`python3 replay.py`, 30 November 2026, g++ 16.2.1, FLINT 3.6.0, MPFR 4.2.2, GMP 6.3.0, Python 3.14.10, mpmath 1.3.0): `PASS_FULL_REPLAY`, partition `PASS_PARTITION` with the counts above, `PASS_NUMERICAL_LEAVES` with 17,337 rows and 6,886 positive leaves, minimum lower bound `1.8039872875022064e-10`. It took 36 minutes on one core of a heavily loaded machine.

# Spherical logarithmic energy is at least the Brauchart–Hardin–Saff prediction minus a constant

Paper: *Spherical logarithmic energy is at least the Brauchart–Hardin–Saff prediction minus a constant* ([doi:10.5281/zenodo.24700039](https://doi.org/10.5281/zenodo.24700039)).

Julius Chandler, XTT. The results, proofs and Lean formalisation in the paper and in this repository were produced by AI systems in research directed by the author at XTT.

Lean 4 proofs for the paper. For every N ≥ 3, the minimum ordered logarithmic energy of N points on the unit sphere is at least the Brauchart–Hardin–Saff prediction B_N minus 5,000,000. This project proves that bound, its version for separated configurations and the asymptotic E_N = B_N + o(N) from one explicit numerical premise. It also proves the ingredients listed in the Scope section without that premise. The premise is checked by the interval certificate in [`certificate/`](certificate/REPLAY.md).

The detailed proof cited by the paper is [proof-appendix.md](proof-appendix.md). [constants.json](constants.json) records the Arb enclosures of the constants it uses, including the harmonic double sum `loss`.

## Build

```sh
lake exe cache get
lake build
lake env lean Axioms.lean
```

`lake exe cache get` downloads the compiled mathlib. `lake build` then compiles the 3,908 modules of this project, most of them generated arithmetic witnesses (see [Generated files](#generated-files)), and takes several CPU-hours. To limit parallelism and memory use, run `LEAN_NUM_THREADS=4 lake build` (or another thread count). `Axioms.lean` is not part of the default target; it prints the axioms used by each theorem in the table below. To replay every module's proofs in the Lean kernel after the build (the modules have no common prefix, so they are named one by one), run

```sh
find . -path ./.lake -prune -o -path ./certificate -prune -o -name '*.lean' -print | sed 's#^\./##; s#^sector-replay/##; s#\.lean$##; s#/#.#g' | grep -v -x Axioms | xargs -n 50 lake env leanchecker -v
```

The largest generated witnesses need several GB of memory each. With limited memory, use `xargs -n 1 -P <jobs>` instead of `xargs -n 50`, one module per process; VERIFY.md records a replay run that way.

[VERIFY.md](VERIFY.md) records the verification of these sources: build, axioms, kernel replay and the replay of the interval certificate.

## Results

| Result in the paper | Lean declaration | File |
| --- | --- | --- |
| Theorems A and B, Corollary C (§1): statements | `SphericalLogEnergy.TheoremA`, `TheoremB`, `CorollaryC` | [SphericalEnergy.lean](SphericalEnergy.lean) |
| Theorems A and B, Corollary C, from the numerical premise (§5.1) | `SphericalLogEnergy.physical_results_of_numeric_tree` | [sector-replay/PhysicalPartitionCertificates.lean](sector-replay/PhysicalPartitionCertificates.lean) |
| The numerical premise: finite margin above 10⁻¹⁰ on every numerical box (§4.1) | `SphericalLogEnergy.OriginalNumericalCertificate` | [sector-replay/PhysicalPartitionCore.lean](sector-replay/PhysicalPartitionCore.lean) |
| Theorem B for 3 ≤ N ≤ 3157 by the diameter bound (§5) | `SphericalLogEnergy.minimum_lower_bound_through_3157`; for every configuration, `SphericalLogEnergy.lower_bound_through_3157` | [SphericalEnergy.lean](SphericalEnergy.lean) |
| Upper bound for the coefficient, by staggered latitude rings (§5, §5.1) | `SphericalLogEnergy.beterminSandierUpper` | [UpperLatitudeCoefficient.lean](UpperLatitudeCoefficient.lean) |
| Partition of the admissible domain: reference box, exclusions and 6,886 numerical boxes (§4.1) | `SphericalLogEnergy.Sector.Archive.cover` | [ArchivedPartition.lean](ArchivedPartition.lean) |
| Reference-box estimate M ≥ 0.0018((d−d\*)² + m² + (w−π/6)²) (§4.1) | `SectorJet.SharedHessian.local_sector_quadratic` | [sector-replay/LocalSectorCurvatureShared.lean](sector-replay/LocalSectorCurvatureShared.lean) |
| Finite-margin error at most 1.9 · 10⁻¹³ on admissible triples (§4.1) | `SphericalLogEnergy.Sector.exactMargin_finite_error` | [PhysicalTruncation.lean](PhysicalTruncation.lean) |
| The checker's straight-line program computes the finite margin (§4.1) | `Smale7.C07.actual_finite_evaluation` | [sector-replay/SectorPhysicalEvaluation.lean](sector-replay/SectorPhysicalEvaluation.lean) |
| 152 numerical boxes checked in Lean (§5.1) | `Smale7.Fast.Profile.FrozenAccumulated6a4106ab8e3f26f2.physical`, `.program`, `.listedCount` | [sector-replay/FrozenAccumulated6a4106ab8e3f26f2.lean](sector-replay/FrozenAccumulated6a4106ab8e3f26f2.lean) |

## Scope

The paper's proof is computer-assisted. Its finite-size bound rests on an interval-arithmetic certificate over a partition with 6,886 numerical boxes.

- **Proved in Lean without premises:** the partition of the admissible sector domain (`Archive.cover`), the quadratic lower bound on the reference box, the finite-margin error bound, the identity between the checker's program and the finite margin, Theorem B and the bound for every configuration in the range 3 ≤ N ≤ 3157, and the upper bound for the coefficient (`beterminSandierUpper`).
- **Proved in Lean from one premise:** Theorems A and B and Corollary C (`physical_results_of_numeric_tree`). The premise `OriginalNumericalCertificate` is a hypothesis of the theorem, not an axiom. It states that the finite 96-node sector action exceeds 1/10000000000 at every point of each of the 6,886 closed numerical boxes of the archived cover.
- **Part of the premise checked in Lean:** 152 of the 6,886 boxes (`FrozenAccumulated6a4106ab8e3f26f2.physical`). `FrozenAccumulated6a4106ab8e3f26f2.completeWith` still takes the other boxes as a premise.
- **Checked outside Lean:** all 6,886 boxes, by the C++ interval checker in [`certificate/`](certificate/REPLAY.md). It uses outward-rounded binary64 arithmetic with MPFR, FLINT/Arb and GMP, and its least lower bound is 1.8039872875022064 · 10⁻¹⁰. The 6,734 boxes outside the Lean subset rest on this checker alone.
- **Not formalised:** the general form of the Green and variational identity, the appendix lemma for a general convex cell, and an archived Arb enclosure of a harmonic double sum. They have written proofs or recorded computations. Lean's deduction of A, B and C does not depend on them: its only hypothesis is the numerical premise, and it proves the trial comparison for the fields it uses.

## Generated files

Most modules under `sector-replay/` are machine-generated arithmetic witnesses. Their names are generated too: they combine parameters of the witness with either the rows of the cover it treats, as in `ProgramS2G96V3382` for row 3382 of `certificate/cover/cover.steps`, or a content hash, as in `S16G24Ce8171e61f1e8a1e1N0S0At69`. The module `FrozenAccumulated6a4106ab8e3f26f2` and its namespace `Smale7.Fast.Profile.FrozenAccumulated6a4106ab8e3f26f2` carry a generated content-addressed name of the same kind (`Smale7` refers to Smale's 7th problem). `lake build` checks every witness in the Lean kernel, so the results do not depend on the programs that produced them. Those programs are not included, and some generated headers still name them (for example `formal/generate_sector.py`).

Six data modules outside `sector-replay/` are produced by the scripts in [`generators/`](generators/), which need Python 3.10 or newer and nothing beyond its standard library:

| Script | Writes | Reads |
| --- | --- | --- |
| `generate_cover.py` | `ArchivedPartition.lean` | `certificate/cover/cover.steps` |
| `generate_constants.py` | `SectorConstantData.lean` | `certificate/inputs/constants.hpp` |
| `generate_gauss.py` | `GaussData.lean`, `GaussWeightData.lean`, `GaussPi.lean` | `generators/c07_nodes.hex` |
| `generate_phases.py` | `PhaseData.lean` | `generators/c07_nodes.hex`, `GaussData.lean` |

`c07_nodes.hex` holds binary64 enclosures of the 96 Gauss–Legendre nodes x_j and weights on [−1, 1] and of cos(kπx_j) and sin(kπx_j) for k = 1, …, 12. Each script checks the SHA-256 digest of its input, and the headers of the generated files name the script or the table they come from. With `--check`, a script compares its output with the Lean files byte for byte instead of writing them. From the repository root:

```sh
python3 -B generators/generate_cover.py --check
python3 -B generators/generate_constants.py --check
python3 -B generators/generate_gauss.py --check
python3 -B generators/generate_phases.py --check
```

## Third-party code

The twenty files under `sector-replay/LeanCert/` are unmodified copies of [LeanCert](https://github.com/alerad/leancert) at commit `76f0ea04a93bfd1ca05edc8dd5c8dee3e475a754`. They keep their upstream copyright notices and are distributed under the Apache License 2.0 ([sector-replay/LEAN_CERT_LICENSE](sector-replay/LEAN_CERT_LICENSE)).

## Versions

- Lean toolchain: `leanprover/lean4:v4.32.0`
- mathlib: commit `81a5d257c8e410db227a6665ed08f64fea08e997`
- Other packages: pinned in [lake-manifest.json](lake-manifest.json)

## Licence

Apache 2.0; see `LICENSE`. The LeanCert files keep their own notices (see Third-party code).

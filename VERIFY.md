# Verification record

Checked on 29 November 2026 from a clean copy of this repository (no build cache), with Lean 4.32.0 and mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`.

## Sources

SHA-256 of the sorted list of SHA-256 sums of every `.lean` file, the lakefile, `lake-manifest.json` and `lean-toolchain`: `40683a9ecb7e22c531cd37323ed2e82cbb59c7ab011adf0a5f4d7ed8b65e3c18`. To reproduce, run this at the repository root:

```sh
find . -path ./.lake -prune -o -type f \( -name '*.lean' -o -name 'lakefile.*' -o -name 'lake-manifest.json' -o -name 'lean-toolchain' \) -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum
```

## Build

`lake build` succeeded (7908 jobs, including the dependencies).

## Axioms

`lake env lean Axioms.lean` reports that all 11 declarations listed there depend only on `propext`, `Classical.choice` and `Quot.sound`:

```
'SphericalLogEnergy.physical_results_of_numeric_tree' depends on axioms: [propext, Classical.choice, Quot.sound]
'SphericalLogEnergy.lower_bound_through_3157' depends on axioms: [propext, Classical.choice, Quot.sound]
'SphericalLogEnergy.minimum_lower_bound_through_3157' depends on axioms: [propext, Classical.choice, Quot.sound]
'SphericalLogEnergy.beterminSandierUpper' depends on axioms: [propext, Classical.choice, Quot.sound]
'SphericalLogEnergy.Sector.Archive.cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'SectorJet.SharedHessian.local_sector_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound]
'SphericalLogEnergy.Sector.exactMargin_finite_error' depends on axioms: [propext, Classical.choice, Quot.sound]
'Smale7.C07.actual_finite_evaluation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Smale7.Fast.Profile.FrozenAccumulated6a4106ab8e3f26f2.listedCount' depends on axioms: [propext, Classical.choice, Quot.sound]
'Smale7.Fast.Profile.FrozenAccumulated6a4106ab8e3f26f2.physical' depends on axioms: [propext, Classical.choice, Quot.sound]
'Smale7.Fast.Profile.FrozenAccumulated6a4106ab8e3f26f2.program' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Kernel replay

`lake env leanchecker -v` replayed all 3,908 project modules in the Lean kernel, with no failures. See the notes below.

## Source scan

Outside comments, the project sources contain no `sorry`, `admit`, `axiom` declaration, `native_decide`, `implemented_by` or `@[extern]`.

## Notes

The build and the axiom check were run on these sources (same source digest). The modules have no common name prefix, so the kernel replay named every module explicitly (the command is in the README).

`certificate/` holds the interval certificate for the 6,886 numerical boxes and its C++ checker; `REPLAY.md` there gives the commands. Its full replay (`python3 replay.py`, 30 November 2026) passed: `PASS_FULL_REPLAY`, 17,337 rows, all 6,886 numerical boxes positive, minimum lower bound 1.8039872875022064e-10 against the required 1e-10. It took 36 minutes on one core.

The four scripts in `generators/` reproduce their six Lean data modules byte for byte (`--check`, 30 November 2026).

`sector-replay/LeanCert/` is unmodified LeanCert (Apache-2.0) and keeps its own licence notices.

Every proof was checked by the Lean kernel during `lake build`, and again by the separate replay with `leanchecker`. Because the generated interval witnesses are large, the replay ran one module per process: 3,600 modules first, then the remaining 308 (the largest witnesses), completed on 30 November 2026. Every module passed.

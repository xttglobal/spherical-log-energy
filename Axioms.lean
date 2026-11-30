/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphericalLogEnergy

-- Theorems A, B and C from the numerical certificate premise `OriginalNumericalCertificate`.
#print axioms SphericalLogEnergy.physical_results_of_numeric_tree
-- The finite range 3 ≤ N ≤ 3157, unconditionally.
#print axioms SphericalLogEnergy.lower_bound_through_3157
#print axioms SphericalLogEnergy.minimum_lower_bound_through_3157
-- The upper asymptotic coefficient (Bétermin–Sandier direction).
#print axioms SphericalLogEnergy.beterminSandierUpper
-- The partition of the admissible domain into the reference box and 6,886 numerical leaves.
#print axioms SphericalLogEnergy.Sector.Archive.cover
-- The quadratic lower bound on the reference box.
#print axioms SectorJet.SharedHessian.local_sector_quadratic
-- The error between the exact margin and the finite 96-node action.
#print axioms SphericalLogEnergy.Sector.exactMargin_finite_error
-- The straight-line program evaluates the finite action at the enclosed constants.
#print axioms Smale7.C07.actual_finite_evaluation
-- The 152 kernel-checked numerical leaves.
#print axioms Smale7.Fast.Profile.FrozenAccumulated6a4106ab8e3f26f2.listedCount
#print axioms Smale7.Fast.Profile.FrozenAccumulated6a4106ab8e3f26f2.physical
#print axioms Smale7.Fast.Profile.FrozenAccumulated6a4106ab8e3f26f2.program

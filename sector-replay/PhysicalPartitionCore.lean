/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhysicalFinitePartition
import LocalSectorCurvature
import FiniteCover

namespace SphericalLogEnergy
open Sector SectorJet

/-- The finite physical margin on each original numerical leaf, with its
original row number and parameter box. -/
def OriginalNumericalCertificate : Prop :=
  numericalClaims (fun _ box => finiteBoxMargin box) Archive.branch1

theorem physical_results_of_finite_certificates
    (localFinite : ∀ p : Smale7.Parameters3,
      localBox.Contains (p 0) (p 1) (p 2) → LocalFiniteBounds (finiteHessian p))
    (numeric : OriginalNumericalCertificate) :
    TheoremA ∧ TheoremB ∧ CorollaryC :=
  physical_results_of_finite_partition
    (fun _ _ _ _ hb => le_trans (by positivity) (physical_local_quadratic_of_finite_bounds localFinite hb))
    (fun _ _ h => claim_of_member h numeric)

end SphericalLogEnergy

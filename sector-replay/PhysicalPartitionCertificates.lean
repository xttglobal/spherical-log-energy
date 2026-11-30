/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhysicalPartitionCore
import LocalSectorCurvatureShared

namespace SphericalLogEnergy
open Sector SectorJet

/-- Every numerical certificate refers to the rectangle and line of an actual
leaf of the archived cover. The local proof uses the physical reference box. -/
theorem physical_results_of_numeric_certificates
    (numeric : ∀ line box, Archive.branch1.HasNumeric line box → finiteBoxMargin box) :
    TheoremA ∧ TheoremB ∧ CorollaryC :=
  physical_results_of_finite_partition (fun _ _ _ _ hb => SharedHessian.local_sector_nonnegative hb) numeric

theorem physical_results_of_numeric_tree
    (numeric : OriginalNumericalCertificate) :
    TheoremA ∧ TheoremB ∧ CorollaryC :=
  physical_results_of_finite_certificates (fun p hp => (SharedHessian.four_local_leaves p hp).2) numeric

end SphericalLogEnergy

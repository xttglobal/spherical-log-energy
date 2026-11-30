/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhysicalPartitionReduction
import PhysicalTruncation

namespace SphericalLogEnergy
open Sector

/-- Use the archive's lower bound for the physical finite action on each original
numeric leaf, together with the full calibrated margin on the reference box. -/
theorem physical_results_of_finite_partition
    (localMargin : ∀ d m w, Admissible d m w → localBox.Contains d m w → 0 ≤ exactMargin d m w)
    (numericFinite : ∀ line box, Archive.branch1.HasNumeric line box →
      ∀ d m w, box.Contains d m w → (1/10000000000 : ℝ) < latticeModel.finiteAction d m w) :
    TheoremA ∧ TheoremB ∧ CorollaryC :=
  physical_results_of_partition localMargin fun line box hleaf d m w ha hb =>
    exactMargin_of_finite_lower ha (by
      simpa only [show (10:ℝ)^10=10000000000 by norm_num] using (numericFinite line box hleaf d m w hb).le)

end SphericalLogEnergy

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ActionS16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149
import RegionS16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149
namespace Smale7.Fast
open SphericalLogEnergy.Sector
theorem archivedS16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149 {n : ℕ} {b : Box} (hs : selectS16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149 n = true) (hb : Archive.branch1.HasNumeric n b)
    (x : Fin 3 → ℝ) (hx : b.Contains (x 0) (x 1) (x 2)) :
    (((1/1000):ℚ):ℝ) ≤ latticeModel.finiteAction (x 0) (x 1) (x 2) := by
  apply S16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149_hull x
  exact subbox_mem (region_of_match checkedRegionS16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149 hb hs) hx
#print axioms archivedS16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149
end Smale7.Fast

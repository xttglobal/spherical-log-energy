/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ActionS4G48V3377X3379X3380X3389X3406X3407
import RegionS4G48V3377X3379X3380X3389X3406X3407
namespace Smale7.Fast
open SphericalLogEnergy.Sector
theorem archivedS4G48V3377X3379X3380X3389X3406X3407 {n : ℕ} {b : Box} (hs : selectS4G48V3377X3379X3380X3389X3406X3407 n = true) (hb : Archive.branch1.HasNumeric n b)
    (x : Fin 3 → ℝ) (hx : b.Contains (x 0) (x 1) (x 2)) :
    (((1/1000000):ℚ):ℝ) ≤ latticeModel.finiteAction (x 0) (x 1) (x 2) := by
  apply S4G48V3377X3379X3380X3389X3406X3407_hull x
  exact subbox_mem (region_of_match checkedRegionS4G48V3377X3379X3380X3389X3406X3407 hb hs) hx
#print axioms archivedS4G48V3377X3379X3380X3389X3406X3407
end Smale7.Fast

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ActionS2G96V3382
import RegionS2G96V3382
namespace Smale7.Fast
open SphericalLogEnergy.Sector
theorem archivedS2G96V3382 {n : ℕ} {b : Box} (hs : selectS2G96V3382 n = true) (hb : Archive.branch1.HasNumeric n b)
    (x : Fin 3 → ℝ) (hx : b.Contains (x 0) (x 1) (x 2)) :
    (((1/1000000):ℚ):ℝ) ≤ latticeModel.finiteAction (x 0) (x 1) (x 2) := by
  apply S2G96V3382_hull x
  exact subbox_mem (region_of_match checkedRegionS2G96V3382 hb hs) hx
#print axioms archivedS2G96V3382
end Smale7.Fast

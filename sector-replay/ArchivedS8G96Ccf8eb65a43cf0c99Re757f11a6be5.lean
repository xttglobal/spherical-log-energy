/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ActionS8G96Ccf8eb65a43cf0c99
import RegionS8G96Ccf8eb65a43cf0c99Re757f11a6be5
namespace Smale7.Fast
open SphericalLogEnergy.Sector
theorem archivedS8G96Ccf8eb65a43cf0c99Re757f11a6be5 {n : ℕ} {b : Box} (hs : selectS8G96Ccf8eb65a43cf0c99Re757f11a6be5 n = true) (hb : Archive.branch1.HasNumeric n b)
    (x : Fin 3 → ℝ) (hx : b.Contains (x 0) (x 1) (x 2)) :
    (((1/1000000000):ℚ):ℝ) ≤ latticeModel.finiteAction (x 0) (x 1) (x 2) := by
  apply S8G96Ccf8eb65a43cf0c99_hull x
  exact subbox_mem (region_of_match checkedRegionS8G96Ccf8eb65a43cf0c99Re757f11a6be5 hb hs) hx
#print axioms archivedS8G96Ccf8eb65a43cf0c99Re757f11a6be5
end Smale7.Fast

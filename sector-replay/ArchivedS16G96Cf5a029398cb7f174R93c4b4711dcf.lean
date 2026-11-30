/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ActionS16G96Cf5a029398cb7f174
import RegionS16G96Cf5a029398cb7f174R93c4b4711dcf
namespace Smale7.Fast
open SphericalLogEnergy.Sector
theorem archivedS16G96Cf5a029398cb7f174R93c4b4711dcf {n : ℕ} {b : Box} (hs : selectS16G96Cf5a029398cb7f174R93c4b4711dcf n = true) (hb : Archive.branch1.HasNumeric n b)
    (x : Fin 3 → ℝ) (hx : b.Contains (x 0) (x 1) (x 2)) :
    (((1/1000000000):ℚ):ℝ) ≤ latticeModel.finiteAction (x 0) (x 1) (x 2) := by
  apply S16G96Cf5a029398cb7f174_hull x
  exact subbox_mem (region_of_match checkedRegionS16G96Cf5a029398cb7f174R93c4b4711dcf hb hs) hx
#print axioms archivedS16G96Cf5a029398cb7f174R93c4b4711dcf
end Smale7.Fast

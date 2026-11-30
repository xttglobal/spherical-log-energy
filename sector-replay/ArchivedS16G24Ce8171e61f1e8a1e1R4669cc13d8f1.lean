/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ActionS16G24Ce8171e61f1e8a1e1
import RegionS16G24Ce8171e61f1e8a1e1R4669cc13d8f1
namespace Smale7.Fast
open SphericalLogEnergy.Sector
theorem archivedS16G24Ce8171e61f1e8a1e1R4669cc13d8f1 {n : ℕ} {b : Box} (hs : selectS16G24Ce8171e61f1e8a1e1R4669cc13d8f1 n = true) (hb : Archive.branch1.HasNumeric n b)
    (x : Fin 3 → ℝ) (hx : b.Contains (x 0) (x 1) (x 2)) :
    (((1/1000000000):ℚ):ℝ) ≤ latticeModel.finiteAction (x 0) (x 1) (x 2) := by
  apply S16G24Ce8171e61f1e8a1e1_hull x
  exact subbox_mem (region_of_match checkedRegionS16G24Ce8171e61f1e8a1e1R4669cc13d8f1 hb hs) hx
#print axioms archivedS16G24Ce8171e61f1e8a1e1R4669cc13d8f1
end Smale7.Fast

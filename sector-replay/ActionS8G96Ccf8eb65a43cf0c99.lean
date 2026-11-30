/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InputsS8G96Ccf8eb65a43cf0c99
namespace Smale7.Fast
open SphericalLogEnergy SphericalLogEnergy.Sector Smale7.C07
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem S8G96Ccf8eb65a43cf0c99_hull (x : Fin 3 → ℝ) (hx : boxS8G96Ccf8eb65a43cf0c99.Contains (x 0) (x 1) (x 2)) :
    (((1/1000000000):ℚ):ℝ) ≤ latticeModel.finiteAction (x 0) (x 1) (x 2) := by
  apply margin boxS8G96Ccf8eb65a43cf0c99 lowerS8G96Ccf8eb65a43cf0c99 (1/1000000000) (by decide +kernel) x hx
  intro i
  rw [← Quick.physicalRegister physicalCalibrationEnclosures x i]
  exact groupEstimateS8G96Ccf8eb65a43cf0c99 i _ (local_mem _ i x boxS8G96Ccf8eb65a43cf0c99 hx _ (pCheckS8G96Ccf8eb65a43cf0c99 i) (constCheckS8G96Ccf8eb65a43cf0c99 i))
end Smale7.Fast

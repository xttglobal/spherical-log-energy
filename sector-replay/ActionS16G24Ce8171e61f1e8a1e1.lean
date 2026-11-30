/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InputsS16G24Ce8171e61f1e8a1e1
namespace Smale7.Fast
open SphericalLogEnergy SphericalLogEnergy.Sector Smale7.C07
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem S16G24Ce8171e61f1e8a1e1_hull (x : Fin 3 → ℝ) (hx : boxS16G24Ce8171e61f1e8a1e1.Contains (x 0) (x 1) (x 2)) :
    (((1/1000000000):ℚ):ℝ) ≤ latticeModel.finiteAction (x 0) (x 1) (x 2) := by
  apply margin boxS16G24Ce8171e61f1e8a1e1 lowerS16G24Ce8171e61f1e8a1e1 (1/1000000000) (by decide +kernel) x hx
  intro i
  rw [← Quick.physicalRegister physicalCalibrationEnclosures x i]
  exact groupEstimateS16G24Ce8171e61f1e8a1e1 i _ (local_mem _ i x boxS16G24Ce8171e61f1e8a1e1 hx _ (pCheckS16G24Ce8171e61f1e8a1e1 i) (constCheckS16G24Ce8171e61f1e8a1e1 i))
end Smale7.Fast

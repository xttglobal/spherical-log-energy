/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InputsS16G96Cf5a029398cb7f174
namespace Smale7.Fast
open SphericalLogEnergy SphericalLogEnergy.Sector Smale7.C07
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem S16G96Cf5a029398cb7f174_hull (x : Fin 3 → ℝ) (hx : boxS16G96Cf5a029398cb7f174.Contains (x 0) (x 1) (x 2)) :
    (((1/1000000000):ℚ):ℝ) ≤ latticeModel.finiteAction (x 0) (x 1) (x 2) := by
  apply margin boxS16G96Cf5a029398cb7f174 lowerS16G96Cf5a029398cb7f174 (1/1000000000) (by decide +kernel) x hx
  intro i
  rw [← Quick.physicalRegister physicalCalibrationEnclosures x i]
  exact groupEstimateS16G96Cf5a029398cb7f174 i _ (local_mem _ i x boxS16G96Cf5a029398cb7f174 hx _ (pCheckS16G96Cf5a029398cb7f174 i) (constCheckS16G96Cf5a029398cb7f174 i))
end Smale7.Fast

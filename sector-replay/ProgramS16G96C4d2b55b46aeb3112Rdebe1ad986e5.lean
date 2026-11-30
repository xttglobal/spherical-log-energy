/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ArchivedS16G96C4d2b55b46aeb3112Rdebe1ad986e5
import SectorPhysicalEvaluation
namespace Smale7.Fast
open SphericalLogEnergy.Sector Smale7.C07
theorem programS16G96C4d2b55b46aeb3112Rdebe1ad986e5 {n : ℕ} {b : Box} (hs : selectS16G96C4d2b55b46aeb3112Rdebe1ad986e5 n = true)
    (hb : Archive.branch1.HasNumeric n b) (x : Parameters3) (hx : b.Contains (x 0) (x 1) (x 2)) :
    (((1/1000000000):ℚ):ℝ) ≤ runReal sectorProgram 2541
      (sectorEnv (archivedValue physicalCalibrationEnclosures) x) sectorOutput :=
  (archivedS16G96C4d2b55b46aeb3112Rdebe1ad986e5 hs hb x hx).trans_eq (actual_finite_evaluation x).symm
#print axioms programS16G96C4d2b55b46aeb3112Rdebe1ad986e5
end Smale7.Fast

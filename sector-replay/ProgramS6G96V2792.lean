/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ArchivedS6G96V2792
import SectorPhysicalEvaluation
namespace Smale7.Fast
open SphericalLogEnergy.Sector Smale7.C07
theorem programS6G96V2792 {n : ℕ} {b : Box} (hs : selectS6G96V2792 n = true)
    (hb : Archive.branch1.HasNumeric n b) (x : Parameters3) (hx : b.Contains (x 0) (x 1) (x 2)) :
    (((1/1000000):ℚ):ℝ) ≤ runReal sectorProgram 2541
      (sectorEnv (archivedValue physicalCalibrationEnclosures) x) sectorOutput :=
  (archivedS6G96V2792 hs hb x hx).trans_eq (actual_finite_evaluation x).symm
#print axioms programS6G96V2792
end Smale7.Fast

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ArchivedS16G96V3379X3384X3406X3407X3415X3416X3422X3446X3450X3475X3476X3481X3484X6531X6538
import SectorPhysicalEvaluation
namespace Smale7.Fast
open SphericalLogEnergy.Sector Smale7.C07
theorem programS16G96V3379X3384X3406X3407X3415X3416X3422X3446X3450X3475X3476X3481X3484X6531X6538 {n : ℕ} {b : Box} (hs : selectS16G96V3379X3384X3406X3407X3415X3416X3422X3446X3450X3475X3476X3481X3484X6531X6538 n = true)
    (hb : Archive.branch1.HasNumeric n b) (x : Parameters3) (hx : b.Contains (x 0) (x 1) (x 2)) :
    (((1/1000000):ℚ):ℝ) ≤ runReal sectorProgram 2541
      (sectorEnv (archivedValue physicalCalibrationEnclosures) x) sectorOutput :=
  (archivedS16G96V3379X3384X3406X3407X3415X3416X3422X3446X3450X3475X3476X3481X3484X6531X6538 hs hb x hx).trans_eq (actual_finite_evaluation x).symm
#print axioms programS16G96V3379X3384X3406X3407X3415X3416X3422X3446X3450X3475X3476X3481X3484X6531X6538
end Smale7.Fast

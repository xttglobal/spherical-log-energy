/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ArchivedS8G48V2717X2718X2721X2722X2724X2726X2727X2746X2747X2751X2752X2754X2758X2761
import SectorPhysicalEvaluation
namespace Smale7.Fast
open SphericalLogEnergy.Sector Smale7.C07
theorem programS8G48V2717X2718X2721X2722X2724X2726X2727X2746X2747X2751X2752X2754X2758X2761 {n : ℕ} {b : Box} (hs : selectS8G48V2717X2718X2721X2722X2724X2726X2727X2746X2747X2751X2752X2754X2758X2761 n = true)
    (hb : Archive.branch1.HasNumeric n b) (x : Parameters3) (hx : b.Contains (x 0) (x 1) (x 2)) :
    (((1/1000000):ℚ):ℝ) ≤ runReal sectorProgram 2541
      (sectorEnv (archivedValue physicalCalibrationEnclosures) x) sectorOutput :=
  (archivedS8G48V2717X2718X2721X2722X2724X2726X2727X2746X2747X2751X2752X2754X2758X2761 hs hb x hx).trans_eq (actual_finite_evaluation x).symm
#print axioms programS8G48V2717X2718X2721X2722X2724X2726X2727X2746X2747X2751X2752X2754X2758X2761
end Smale7.Fast

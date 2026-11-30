/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ProgramS16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149
import ProgramS6G96V2792
import ProgramS16G96V3379X3384X3406X3407X3415X3416X3422X3446X3450X3475X3476X3481X3484X6531X6538
import ProgramS8G48V2717X2718X2721X2722X2724X2726X2727X2746X2747X2751X2752X2754X2758X2761
import ProgramS4G48V3377X3379X3380X3389X3406X3407
import ProgramS2G96V3382
import ProgramS2G96V3444
namespace Smale7.Fast
open SphericalLogEnergy.Sector Smale7.C07
def selectedValueRegion (n : ℕ) : Bool := selectS16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149 n || selectS6G96V2792 n || selectS16G96V3379X3384X3406X3407X3415X3416X3422X3446X3450X3475X3476X3481X3484X6531X6538 n || selectS8G48V2717X2718X2721X2722X2724X2726X2727X2746X2747X2751X2752X2754X2758X2761 n || selectS4G48V3377X3379X3380X3389X3406X3407 n || selectS2G96V3382 n || selectS2G96V3444 n
def archivedValueLines : List ℕ := [29,32,33,37,38,44,73,79,81,82,89,94,95,142,146,149,2717,2718,2721,2722,2724,2726,2727,2746,2747,2751,2752,2754,2758,2761,2792,3377,3379,3380,3382,3384,3389,3406,3407,3415,3416,3422,3444,3446,3450,3475,3476,3481,3484,6531,6538]
def coveredNumericalLines : List ℕ := [29,32,33,37,38,44,45,73,79,81,82,89,90,92,94,95,99,100,106,107,140,142,143,146,147,149,150,154,155,161,162,2717,2718,2721,2722,2724,2726,2727,2746,2747,2751,2752,2754,2755,2758,2759,2761,2762,2792,3377,3379,3380,3382,3384,3389,3392,3406,3407,3408,3415,3416,3422,3428,3444,3446,3450,3453,3475,3476,3481,3484,3490,3491,3496,3499,6531,6534,6538,6541,6563,6564,6569,6572,6580,6581]
theorem allValueLinesSelected : archivedValueLines.all selectedValueRegion = true := by decide +kernel
theorem allCoveredLinesSelected : coveredNumericalLines.all selectedValueRegion = true := by decide +kernel
theorem selectedAction {n : ℕ} {b : Box} (hs : selectedValueRegion n = true)
    (hb : Archive.branch1.HasNumeric n b) (x : Parameters3) (hx : b.Contains (x 0) (x 1) (x 2)) :
    (1/1000000:ℝ) ≤ latticeModel.finiteAction (x 0) (x 1) (x 2) := by
  by_cases h0 : selectS16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149 n = true
  · exact le_trans (by norm_num) (archivedS16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149 h0 hb x hx)
  by_cases h1 : selectS6G96V2792 n = true
  · exact le_trans (by norm_num) (archivedS6G96V2792 h1 hb x hx)
  by_cases h2 : selectS16G96V3379X3384X3406X3407X3415X3416X3422X3446X3450X3475X3476X3481X3484X6531X6538 n = true
  · exact le_trans (by norm_num) (archivedS16G96V3379X3384X3406X3407X3415X3416X3422X3446X3450X3475X3476X3481X3484X6531X6538 h2 hb x hx)
  by_cases h3 : selectS8G48V2717X2718X2721X2722X2724X2726X2727X2746X2747X2751X2752X2754X2758X2761 n = true
  · exact le_trans (by norm_num) (archivedS8G48V2717X2718X2721X2722X2724X2726X2727X2746X2747X2751X2752X2754X2758X2761 h3 hb x hx)
  by_cases h4 : selectS4G48V3377X3379X3380X3389X3406X3407 n = true
  · exact le_trans (by norm_num) (archivedS4G48V3377X3379X3380X3389X3406X3407 h4 hb x hx)
  by_cases h5 : selectS2G96V3382 n = true
  · exact le_trans (by norm_num) (archivedS2G96V3382 h5 hb x hx)
  by_cases h6 : selectS2G96V3444 n = true
  · exact le_trans (by norm_num) (archivedS2G96V3444 h6 hb x hx)
  simp [selectedValueRegion,h0,h1,h2,h3,h4,h5,h6] at hs
theorem coveredLineMargin {n : ℕ} {b : Box} (hm : n ∈ coveredNumericalLines)
    (hb : Archive.branch1.HasNumeric n b) (d m w : ℝ) (hx : b.Contains d m w) :
    (1/10000000000:ℝ) < latticeModel.finiteAction d m w := by
  have hs := List.all_eq_true.mp allCoveredLinesSelected n hm
  exact lt_of_lt_of_le (by norm_num : (1/10000000000:ℝ) < 1/1000000) (selectedAction hs hb ![d,m,w] hx)
theorem valueLeafMargin {n : ℕ} {b : Box} (hm : n ∈ archivedValueLines)
    (hb : Archive.branch1.HasNumeric n b) (d m w : ℝ) (hx : b.Contains d m w) :
    (1/10000000000:ℝ) < latticeModel.finiteAction d m w := by
  have hs := List.all_eq_true.mp allValueLinesSelected n hm
  exact lt_of_lt_of_le (by norm_num : (1/10000000000:ℝ) < 1/1000000) (selectedAction hs hb ![d,m,w] hx)
theorem finiteMargins_of_remaining
    (rest : ∀ n b, selectedValueRegion n = false → Archive.branch1.HasNumeric n b →
      ∀ d m w, b.Contains d m w → (1/10000000000:ℝ) < latticeModel.finiteAction d m w)
    {n : ℕ} {b : Box} (hb : Archive.branch1.HasNumeric n b)
    (d m w : ℝ) (hx : b.Contains d m w) :
    (1/10000000000:ℝ) < latticeModel.finiteAction d m w := by
  cases hs : selectedValueRegion n with
  | false => exact rest n b hs hb d m w hx
  | true => exact lt_of_lt_of_le (by norm_num : (1/10000000000:ℝ) < 1/1000000) (selectedAction hs hb ![d,m,w] hx)
theorem selectedSectorOutput {n : ℕ} {b : Box} (hs : selectedValueRegion n = true)
    (hb : Archive.branch1.HasNumeric n b) (x : Parameters3) (hx : b.Contains (x 0) (x 1) (x 2)) :
    (1/1000000:ℝ) ≤ runReal sectorProgram 2541
      (sectorEnv (archivedValue physicalCalibrationEnclosures) x) sectorOutput :=
  (selectedAction hs hb x hx).trans_eq (actual_finite_evaluation x).symm
#print axioms valueLeafMargin
#print axioms coveredLineMargin
#print axioms selectedSectorOutput
#print axioms finiteMargins_of_remaining
end Smale7.Fast

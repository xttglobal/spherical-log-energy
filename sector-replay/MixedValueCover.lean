/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PartialRegions
import ProgramS16G96Cf5a029398cb7f174R93c4b4711dcf
import ProgramS16G96C4d2b55b46aeb3112Rdebe1ad986e5
import ProgramS8G96Ccf8eb65a43cf0c99Re757f11a6be5
import ProgramS16G24Ce8171e61f1e8a1e1R4669cc13d8f1

namespace Smale7.Fast
open SphericalLogEnergy.Sector Smale7.C07

private def mixedRectangle0 : PartialRegion where
  accepts := selectS16G96Cf5a029398cb7f174R93c4b4711dcf
  margin := by
    intro n box hs hb d m w hx
    exact lt_of_lt_of_le (by norm_num) (archivedS16G96Cf5a029398cb7f174R93c4b4711dcf hs hb ![d,m,w] hx)

private def mixedRectangle1 : PartialRegion where
  accepts := selectS16G96C4d2b55b46aeb3112Rdebe1ad986e5
  margin := by
    intro n box hs hb d m w hx
    exact lt_of_lt_of_le (by norm_num) (archivedS16G96C4d2b55b46aeb3112Rdebe1ad986e5 hs hb ![d,m,w] hx)

private def mixedRectangle2 : PartialRegion where
  accepts := selectS8G96Ccf8eb65a43cf0c99Re757f11a6be5
  margin := by
    intro n box hs hb d m w hx
    exact lt_of_lt_of_le (by norm_num) (archivedS8G96Ccf8eb65a43cf0c99Re757f11a6be5 hs hb ![d,m,w] hx)

private def mixedRectangle3 : PartialRegion where
  accepts := selectS16G24Ce8171e61f1e8a1e1R4669cc13d8f1
  margin := by
    intro n box hs hb d m w hx
    exact lt_of_lt_of_le (by norm_num) (archivedS16G24Ce8171e61f1e8a1e1R4669cc13d8f1 hs hb ![d,m,w] hx)

def mixedValueRegion : PartialRegion := (PartialRegion.join (PartialRegion.join checkedVRegion mixedRectangle0) (PartialRegion.join mixedRectangle1 (PartialRegion.join mixedRectangle2 mixedRectangle3)))
def mixedValueLines : List ℕ := [15,17,18,20,22,23,29,32,33,37,38,40,41,44,45,73,79,81,82,89,90,92,94,95,99,100,106,107,140,142,143,146,147,149,150,154,155,161,162,2717,2718,2721,2722,2724,2726,2727,2746,2747,2751,2752,2754,2755,2758,2759,2761,2762,2792,3377,3379,3380,3382,3384,3389,3392,3406,3407,3408,3415,3416,3422,3428,3444,3446,3450,3453,3475,3476,3481,3484,3490,3491,3496,3499,6531,6534,6538,6541,6563,6564,6569,6572,6580,6581,6633,6636,6662,6672,6678,6679,8176,8212,8215,9572,9575,9579,9582,9615,9621,9622,9632,9638,9639,9740,9743,9808,9819,11815,11818,11858,11861,12458,12823,12826,12830,12833,14160,14163,14167,14170,14261,14282,14429,14432,14438,14441,14536,14557,16759,16762,16766,16769,16804,16807,16811,16814,16971,16974,16980,16983,17058,17079]
theorem mixedRowsChecked : mixedValueLines.all mixedValueRegion.accepts = true := by decide +kernel

theorem mixedLineMargin {n : ℕ} {b : Box} (hm : n ∈ mixedValueLines)
    (hb : Archive.branch1.HasNumeric n b) (d m w : ℝ) (hx : b.Contains d m w) :
    (1/10000000000:ℝ) < latticeModel.finiteAction d m w :=
  mixedValueRegion.margin (List.all_eq_true.mp mixedRowsChecked n hm) hb d m w hx

theorem mixedProgramMargin {n : ℕ} {b : Box} (hm : n ∈ mixedValueLines)
    (hb : Archive.branch1.HasNumeric n b) (x : Parameters3) (hx : b.Contains (x 0) (x 1) (x 2)) :
    (1/10000000000:ℝ) < runReal sectorProgram 2541
      (sectorEnv (archivedValue physicalCalibrationEnclosures) x) sectorOutput :=
  (mixedLineMargin hm hb (x 0) (x 1) (x 2) hx).trans_eq (actual_finite_evaluation x).symm

#print axioms mixedLineMargin
#print axioms mixedProgramMargin
end Smale7.Fast

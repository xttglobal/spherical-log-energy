/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InputsS2G96V3382
namespace Smale7.Fast
open SphericalLogEnergy SphericalLogEnergy.Sector Smale7.C07
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem S2G96V3382_hull (x : Fin 3 → ℝ) (hx : boxS2G96V3382.Contains (x 0) (x 1) (x 2)) :
    (((1/1000000):ℚ):ℝ) ≤ latticeModel.finiteAction (x 0) (x 1) (x 2) := by
  apply margin boxS2G96V3382 lowerS2G96V3382 (1/1000000) (by decide +kernel) x hx
  intro i
  rw [← Quick.physicalRegister physicalCalibrationEnclosures x i]
  exact groupEstimateS2G96V3382 i _ (local_mem _ i x boxS2G96V3382 hx _ (pCheckS2G96V3382 i) (constCheckS2G96V3382 i))
def S2G96V3382_box3382 : Sector.Box := ⟨(3778813709652663/9007199254740992),(1937019536034819/4503599627370496),(0/1),(4998995586381251/72057594037927936),(0/1),(4998995586381251/36028797018963968)⟩
theorem S2G96V3382_row3382 (x : Fin 3 → ℝ) (hx : S2G96V3382_box3382.Contains (x 0) (x 1) (x 2)) :
    (((1/1000000):ℚ):ℝ) ≤ latticeModel.finiteAction (x 0) (x 1) (x 2) := by
  apply S2G96V3382_hull x
  rcases hx with ⟨a,b,c,d,e,f⟩
  exact ⟨(by norm_num [boxS2G96V3382,S2G96V3382_box3382] : (boxS2G96V3382.dl:ℝ) ≤ S2G96V3382_box3382.dl).trans a,
    b.trans (by norm_num [boxS2G96V3382,S2G96V3382_box3382] : (S2G96V3382_box3382.dh:ℝ) ≤ boxS2G96V3382.dh),
    (by norm_num [boxS2G96V3382,S2G96V3382_box3382] : (boxS2G96V3382.ml:ℝ) ≤ S2G96V3382_box3382.ml).trans c,
    d.trans (by norm_num [boxS2G96V3382,S2G96V3382_box3382] : (S2G96V3382_box3382.mh:ℝ) ≤ boxS2G96V3382.mh),
    (by norm_num [boxS2G96V3382,S2G96V3382_box3382] : (boxS2G96V3382.wl:ℝ) ≤ S2G96V3382_box3382.wl).trans e,
    f.trans (by norm_num [boxS2G96V3382,S2G96V3382_box3382] : (S2G96V3382_box3382.wh:ℝ) ≤ boxS2G96V3382.wh)⟩
#print axioms S2G96V3382_row3382
end Smale7.Fast

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InputsS2G96V3444
namespace Smale7.Fast
open SphericalLogEnergy SphericalLogEnergy.Sector Smale7.C07
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem S2G96V3444_hull (x : Fin 3 → ℝ) (hx : boxS2G96V3444.Contains (x 0) (x 1) (x 2)) :
    (((1/1000000):ℚ):ℝ) ≤ latticeModel.finiteAction (x 0) (x 1) (x 2) := by
  apply margin boxS2G96V3444 lowerS2G96V3444 (1/1000000) (by decide +kernel) x hx
  intro i
  rw [← Quick.physicalRegister physicalCalibrationEnclosures x i]
  exact groupEstimateS2G96V3444 i _ (local_mem _ i x boxS2G96V3444 hx _ (pCheckS2G96V3444 i) (constCheckS2G96V3444 i))
def S2G96V3444_box3444 : Sector.Box := ⟨(1937019536034819/4503599627370496),(3969264434486613/9007199254740992),(0/1),(4998995586381251/72057594037927936),(0/1),(4998995586381251/36028797018963968)⟩
theorem S2G96V3444_row3444 (x : Fin 3 → ℝ) (hx : S2G96V3444_box3444.Contains (x 0) (x 1) (x 2)) :
    (((1/1000000):ℚ):ℝ) ≤ latticeModel.finiteAction (x 0) (x 1) (x 2) := by
  apply S2G96V3444_hull x
  rcases hx with ⟨a,b,c,d,e,f⟩
  exact ⟨(by norm_num [boxS2G96V3444,S2G96V3444_box3444] : (boxS2G96V3444.dl:ℝ) ≤ S2G96V3444_box3444.dl).trans a,
    b.trans (by norm_num [boxS2G96V3444,S2G96V3444_box3444] : (S2G96V3444_box3444.dh:ℝ) ≤ boxS2G96V3444.dh),
    (by norm_num [boxS2G96V3444,S2G96V3444_box3444] : (boxS2G96V3444.ml:ℝ) ≤ S2G96V3444_box3444.ml).trans c,
    d.trans (by norm_num [boxS2G96V3444,S2G96V3444_box3444] : (S2G96V3444_box3444.mh:ℝ) ≤ boxS2G96V3444.mh),
    (by norm_num [boxS2G96V3444,S2G96V3444_box3444] : (boxS2G96V3444.wl:ℝ) ≤ S2G96V3444_box3444.wl).trans e,
    f.trans (by norm_num [boxS2G96V3444,S2G96V3444_box3444] : (S2G96V3444_box3444.wh:ℝ) ≤ boxS2G96V3444.wh)⟩
#print axioms S2G96V3444_row3444
end Smale7.Fast

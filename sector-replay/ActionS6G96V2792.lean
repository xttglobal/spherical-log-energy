/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InputsS6G96V2792
namespace Smale7.Fast
open SphericalLogEnergy SphericalLogEnergy.Sector Smale7.C07
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem S6G96V2792_hull (x : Fin 3 → ℝ) (hx : boxS6G96V2792.Contains (x 0) (x 1) (x 2)) :
    (((1/1000000):ℚ):ℝ) ≤ latticeModel.finiteAction (x 0) (x 1) (x 2) := by
  apply margin boxS6G96V2792 lowerS6G96V2792 (1/1000000) (by decide +kernel) x hx
  intro i
  rw [← Quick.physicalRegister physicalCalibrationEnclosures x i]
  exact groupEstimateS6G96V2792 i _ (local_mem _ i x boxS6G96V2792 hx _ (pCheckS6G96V2792 i) (constCheckS6G96V2792 i))
def S6G96V2792_box2792 : Sector.Box := ⟨(3302686897567789/9007199254740992),(849478064996191/2251799813685248),(0/1),(4998995586381251/72057594037927936),(4998995586381251/18014398509481984),(1562186120744141/4503599627370496)⟩
theorem S6G96V2792_row2792 (x : Fin 3 → ℝ) (hx : S6G96V2792_box2792.Contains (x 0) (x 1) (x 2)) :
    (((1/1000000):ℚ):ℝ) ≤ latticeModel.finiteAction (x 0) (x 1) (x 2) := by
  apply S6G96V2792_hull x
  rcases hx with ⟨a,b,c,d,e,f⟩
  exact ⟨(by norm_num [boxS6G96V2792,S6G96V2792_box2792] : (boxS6G96V2792.dl:ℝ) ≤ S6G96V2792_box2792.dl).trans a,
    b.trans (by norm_num [boxS6G96V2792,S6G96V2792_box2792] : (S6G96V2792_box2792.dh:ℝ) ≤ boxS6G96V2792.dh),
    (by norm_num [boxS6G96V2792,S6G96V2792_box2792] : (boxS6G96V2792.ml:ℝ) ≤ S6G96V2792_box2792.ml).trans c,
    d.trans (by norm_num [boxS6G96V2792,S6G96V2792_box2792] : (S6G96V2792_box2792.mh:ℝ) ≤ boxS6G96V2792.mh),
    (by norm_num [boxS6G96V2792,S6G96V2792_box2792] : (boxS6G96V2792.wl:ℝ) ≤ S6G96V2792_box2792.wl).trans e,
    f.trans (by norm_num [boxS6G96V2792,S6G96V2792_box2792] : (S6G96V2792_box2792.wh:ℝ) ≤ boxS6G96V2792.wh)⟩
#print axioms S6G96V2792_row2792
end Smale7.Fast

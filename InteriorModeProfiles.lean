/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InteriorHarmonicTail

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Finset Set

def tailValue (L A : ℂ) (u : ℝ) := ∑' j : ℕ,fullRadialCoefficient L A u (j+12)
def tailRadial (L A : ℂ) (u x : ℝ) := ∑' j : ℕ,
  (fullOrder (j+12):ℂ)*fullRadialCoefficient L A u (j+12)*(x:ℂ)^(fullOrder (j+12)-1)
def tailAngular (L A : ℂ) (u x : ℝ) := ∑' j : ℕ,
  fullAngularCoefficient L A u (j+12)*(x:ℂ)^(fullOrder (j+12)-1)

theorem profile_power {x : ℝ} (hx : x∈Icc (0:ℝ) 1) {n : ℕ} (hn : 2≤n) :
    ‖(x:ℂ)^(n-1)‖≤x := by
  rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1]
  simpa using pow_le_pow_of_le_one hx.1 hx.2 (show 1≤n-1 by omega)

theorem tail_profiles {L A : ℂ} (hL : ‖L‖≤0.631) (hA : ‖A‖≤2.2) (u : ℝ) {x : ℝ} (hx : x∈Icc (0:ℝ) 1) :
    ‖tailValue L A u‖ ≤ 374/10^20 ∧
    ‖tailRadial L A u x‖ ≤ (286/10^18)*x ∧
    ‖tailAngular L A u x‖ ≤ (572/10^19)*x := by
  obtain ⟨hs,hb⟩ := weighted_modes_tail hL
  obtain ⟨ht,hv⟩ := unweighted_modes_tail hL
  let g (j : ℕ) := (fullOrder (j+12):ℝ)*‖fullRadialPower L (j+12)‖
  have hp (j : ℕ) := profile_power hx (show 2≤fullOrder (j+12) by unfold fullOrder; omega)
  refine ⟨(tsum_of_norm_bounded (ht.hasSum.mul_left 11) (fun j => (fullMode_majorants hL hA u (j+12)).1)).trans
    (by linarith only [hv]),?_,?_⟩
  · apply (tsum_of_norm_bounded ((hs.hasSum.mul_left 11).mul_right x) ?_).trans
    · exact mul_le_mul_of_nonneg_right (by linarith only [hb] : 11*(∑' j,g j)≤286/10^18) hx.1
    · intro j
      rw [norm_mul,norm_mul,Complex.norm_natCast]
      have h := mul_le_mul_of_nonneg_left (fullMode_majorants hL hA u (j+12)).1 (Nat.cast_nonneg (fullOrder (j+12)))
      apply mul_le_mul (h.trans_eq (by ring)) (hp j) (norm_nonneg _) (by positivity)
  · apply (tsum_of_norm_bounded ((hs.hasSum.mul_left 2.2).mul_right x) ?_).trans
    · exact mul_le_mul_of_nonneg_right (by linarith only [hb] : 2.2*(∑' j,g j)≤572/10^19) hx.1
    · intro j
      rw [norm_mul]
      exact mul_le_mul (fullMode_majorants hL hA u (j+12)).2 (hp j) (norm_nonneg _) (by positivity)

end SphericalLogEnergy.Sector

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

noncomputable section

namespace SphericalLogEnergy.Gauss
open Finset Complex

def iRe (k : ℕ) : ℤ := if k%4=0 then 1 else if k%4=2 then -1 else 0
def iIm (k : ℕ) : ℤ := if k%4=1 then 1 else if k%4=3 then -1 else 0

theorem i_power (k : ℕ) : I^k = (iRe k:ℂ)+(iIm k:ℂ)*I := by
  rw [I_pow_eq_pow_mod]
  have h := Nat.mod_lt k (by decide : 0 < 4)
  interval_cases hk : k%4 <;> simp [iRe,iIm,hk,I_sq,I_pow_three]

def trigCoefficient (part : ℕ → ℤ) (q : ℚ) : ℚ :=
  ∑ k ∈ range 32, (part k:ℚ)*q^k/k.factorial

def smallPhase (q : ℚ) : ℂ :=
  (trigCoefficient iRe q:ℂ)+(trigCoefficient iIm q:ℂ)*I

theorem smallPhase_eq (q : ℚ) : smallPhase q =
    ∑ k ∈ range 32, ((q:ℂ)*I)^k/k.factorial := by
  unfold smallPhase trigCoefficient
  push_cast
  rw [sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  rw [mul_pow, i_power]
  ring

theorem smallPhase_error (q : ℚ) (hq : |(q:ℝ)| ≤ 1/16) :
    ‖Complex.exp ((q:ℂ)*I) - smallPhase q‖ ≤ 1/2^126 := by
  rw [smallPhase_eq]
  apply (norm_exp_sub_sum_le_norm_mul_exp _ _).trans
  have hn : ‖(q:ℂ)*I‖ = |(q:ℝ)| := by rw [norm_mul, norm_I, mul_one, ← Complex.ofReal_ratCast, norm_real, Real.norm_eq_abs]
  rw [hn]
  have he := (Real.exp_le_exp.mpr (by linarith : |(q:ℝ)| ≤ 1)).trans Real.exp_one_lt_three.le
  apply (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hq 32) he (Real.exp_pos _).le (by positivity)).trans
  norm_num

theorem phase_lipschitz (x y : ℝ) : ‖Complex.exp (x*I)-Complex.exp (y*I)‖ ≤ 2*|x-y| := by
  apply (norm_le_abs_re_add_abs_im _).trans
  simp only [Complex.sub_re, Complex.sub_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  linarith only [Real.abs_sin_sub_sin_le x y, Real.abs_cos_sub_cos_le x y]

theorem phase_square_error {z a b : ℂ} {e r : ℝ} (hz : ‖z‖ = 1) (he : ‖z-a‖ ≤ e)
    (he₁ : e ≤ 1) (hr : ‖a^2-b‖ ≤ r) : ‖z^2-b‖ ≤ 3*e+r := by
  have hnorm : ‖a‖ ≤ 2 := by
    have h := norm_add_le (a-z) z
    rw [sub_add_cancel, norm_sub_rev, hz] at h
    linarith
  have h := norm_add_le z a
  rw [hz] at h
  have hsq : ‖z^2-a^2‖ ≤ 3*e := by
    rw [sq_sub_sq, norm_mul, mul_comm ‖z+a‖]
    apply (mul_le_mul he (by linarith : ‖z+a‖ ≤ 3) (norm_nonneg _) (by linarith [norm_nonneg (z-a)])).trans
    linarith
  have ht := dist_triangle (z^2) (a^2) b
  simp only [dist_eq_norm] at ht
  linarith

end SphericalLogEnergy.Gauss

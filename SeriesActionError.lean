/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RadialModes
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Set MeasureTheory

/-- Change in one squared derivative when the omitted modes contribute e. -/
private theorem square_error {z e : ℂ} {A B x : ℝ} (hx : 0≤x)
    (ha : ‖z‖≤A*x) (hb : ‖e‖≤B*x) :
    ‖(z+e)^2-z^2‖≤(2*A*B+B^2)*x^2 := by
  have he : (z+e)^2-z^2=2*z*e+e^2 := by ring
  rw [he]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul,norm_pow]; norm_num
  have h₁ := mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)
  have h₂ := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hb)).mpr hb
  nlinarith only [h₁,h₂]

def energyRemainder (D E dD dE : ℝ → ℂ) :=
  ∫ x in (0:ℝ)..1,(((D x+dD x)^2-(D x)^2)+((E x+dE x)^2-(E x)^2))*(x:ℂ)

/-- The radial area measure supplies the factor 1/4 when both derivative profiles
vanish at least linearly in the normalized radius. -/
theorem energyRemainder_bound {D E dD dE : ℝ → ℂ} {a b e f : ℝ}
    (h : ∀ x∈Icc (0:ℝ) 1, ‖D x‖≤a*x ∧ ‖E x‖≤b*x ∧ ‖dD x‖≤e*x ∧ ‖dE x‖≤f*x) :
    ‖energyRemainder D E dD dE‖ ≤ ((2*a*e+e^2)+(2*b*f+f^2))/4 := by
  let C := (2*a*e+e^2)+(2*b*f+f^2)
  have hi : IntervalIntegrable (fun x : ℝ => C*x^3) volume 0 1 :=
    (continuous_const.mul (continuous_id.pow 3)).intervalIntegrable ..
  have h₁ := h 1 (by simp)
  simp only [mul_one] at h₁
  have hC : 0≤C := by
    dsimp [C]
    have ha := (norm_nonneg _).trans h₁.1
    have hb := (norm_nonneg _).trans h₁.2.1
    have he := (norm_nonneg _).trans h₁.2.2.1
    have hf := (norm_nonneg _).trans h₁.2.2.2
    positivity
  apply (intervalIntegral.norm_integral_le_abs_of_norm_le (g:=fun x : ℝ => C*x^3) ?_ hi).trans_eq
  · rw [intervalIntegral.integral_const_mul,integral_pow]
    norm_num
    rw [abs_of_nonneg (by positivity)]
    ring
  · rw [uIoc_of_le (by norm_num)]
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with x hx
    obtain ⟨hD,hE,hd,he⟩ := h x (Ioc_subset_Icc_self hx)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.1]
    calc
      _ ≤ ((2*a*e+e^2)*x^2+(2*b*f+f^2)*x^2)*x := by
        apply mul_le_mul_of_nonneg_right _ hx.1.le
        exact (norm_add_le ..).trans (add_le_add (square_error hx.1.le hD hd) (square_error hx.1.le hE he))
      _ = _ := by dsimp [C]; ring

theorem energyRemainder_numeric {D E dD dE : ℝ → ℂ}
    (h : ∀ x∈Icc (0:ℝ) 1, ‖D x‖≤200*x ∧ ‖E x‖≤1125*x ∧
      ‖dD x‖≤(3/10^16)*x ∧ ‖dE x‖≤(82/10^17)*x) :
    ‖energyRemainder D E dD dE‖ ≤ 5/10^13 := (energyRemainder_bound h).trans (by norm_num)

end SphericalLogEnergy.Sector

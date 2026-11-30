/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Calibration
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

noncomputable section

namespace SphericalLogEnergy

open Real Set MeasureTheory

/-- The radial and angular Dirichlet multipliers and the area multiplier
in the gnomonic chart, with x = r²/ρ². -/
theorem metric_factor_bounds {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ sqrt (1+x)-1 ∧ sqrt (1+x)-1 ≤ x/2 ∧
    0 ≤ 1-(sqrt (1+x))⁻¹ ∧ 1-(sqrt (1+x))⁻¹ ≤ x/2 ∧
    0 ≤ 1-(sqrt (1+x))⁻¹^3 ∧ 1-(sqrt (1+x))⁻¹^3 ≤ 3*x/2 := by
  let s := sqrt (1+x)
  have hsq : s^2 = 1+x := sq_sqrt (by linarith)
  have hs : 1 ≤ s := le_sqrt_of_sq_le (by linarith)
  have hpos : 0 < s := by linarith
  have hhalf : s-1 ≤ x/2 := by nlinarith [sq_nonneg (s-1)]
  have hi : s⁻¹ ≤ 1 := (inv_le_one₀ hpos).mpr hs
  have hi0 := inv_pos.mpr hpos
  have hih : 1-s⁻¹ ≤ s-1 := by
    apply (mul_le_mul_iff_left₀ hpos).mp
    rw [sub_mul, inv_mul_cancel₀ hpos.ne', one_mul]
    nlinarith [sq_nonneg (s-1)]
  have h3 : s⁻¹^3 ≤ 1 := by simpa using pow_le_pow_left₀ hi0.le hi 3
  have hd : 1-s⁻¹^3 ≤ 3*(1-s⁻¹) := by
    nlinarith [mul_nonneg (sq_nonneg (1-s⁻¹)) (by linarith : 0 ≤ s⁻¹+2)]
  exact ⟨by linarith, hhalf, by linarith, hih.trans hhalf, by linarith, by linarith⟩

theorem pointwise_gradient_transfer {r radial angular : ℝ} (hr : 0 < r)
    (hrd : |radial| ≤ 21/r + 800*r) (hang : |angular| ≤ 3+6300*r^2) :
    (radial^2 + angular^2/r^2)*r^2 ≤ 900+80660000*r^4 := by
  have h₁ := mul_le_mul_of_nonneg_right hrd hr.le
  rw [add_mul, div_mul_cancel₀ _ hr.ne'] at h₁
  have h₂ := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hr.le) h₁ 2
  rw [mul_pow, sq_abs] at h₂
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) hang 2
  rw [sq_abs] at h₃
  rw [add_mul, div_mul_cancel₀ _ (pow_ne_zero _ hr.ne')]
  nlinarith only [h₂, h₃, sq_nonneg (21-800*r^2), sq_nonneg (3-6300*r^2)]

theorem radial_dirichlet_integral (R : ℝ) :
    (∫ r in (0:ℝ)..R, (900+80660000*r^4)*r) = 450*R^2+80660000*R^6/6 := by
  have eqn (r : ℝ) : (900+80660000*r^4)*r = 900*r^1+80660000*r^5 := by ring
  simp_rw [eqn]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous (fun r : ℝ => 900*r^1)).intervalIntegrable ..)
    ((by fun_prop : Continuous (fun r : ℝ => 80660000*r^5)).intervalIntegrable ..)]
  simp only [intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  <;> ring

theorem radial_mass_integral {R : ℝ} (hR : 0 ≤ R) :
    (∫ r in (0:ℝ)..R, (-log r+36)*r^3) = R^4*(-log R/4+1/16+9) := by
  let F := fun r : ℝ => r^4*(-log r/4+1/16+9)
  have hcont : Continuous F := by
    have e : F = fun r : ℝ => -(r^3*(r*log r))/4+r^4*(1/16+9) := by
      funext r; dsimp [F]; ring
    rw [e]
    exact ((continuous_id.pow 3).mul continuous_mul_log).neg.div_const 4 |>.add ((continuous_id.pow 4).mul continuous_const)
  have hc : Continuous (fun r : ℝ => (-log r+36)*r^3) := by
    have e (r : ℝ) : (-log r+36)*r^3 = -(r^2*(r*log r))+36*r^3 := by ring
    simp_rw [e]
    exact ((continuous_id.pow 2).mul continuous_mul_log).neg.add (continuous_const.mul (continuous_id.pow 3))
  have hd (r : ℝ) (h : r ∈ Ioo 0 R) : HasDerivAt F ((-log r+36)*r^3) r := by
    have H := ((hasDerivAt_pow 4 r).mul
      ((((hasDerivAt_log h.1.ne').neg.div_const 4).add_const (1/16)).add_const 9))
    apply H.congr_deriv
    dsimp
    field_simp [h.1.ne']
    <;> ring
  simpa [F] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR
    hcont.continuousOn hd (hc.intervalIntegrable ..)

theorem integrated_dirichlet_majorant :
    2*π*(∫ r in (0:ℝ)..clipRadius, (900+80660000*r^4)*r) < 4817583.975 := by
  rw [radial_dirichlet_integral]
  exact dirichlet_transfer_constant

theorem integrated_mass_majorant :
    12*π*(2*π*(∫ r in (0:ℝ)..clipRadius, (-log r+36)*r^3)) < 322.209 := by
  rw [radial_mass_integral (show 0 ≤ clipRadius from sqrt_nonneg _)]
  convert mass_transfer_constant using 1 <;> ring

end SphericalLogEnergy

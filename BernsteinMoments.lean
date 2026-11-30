/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChebyshev
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.CircleAverage

noncomputable section
namespace SphericalLogEnergy.Gauss
open Real Complex Set Metric MeasureTheory AddCircle

def joukowski (z : ℂ) : ℂ := (z+z⁻¹)/2

def circleMoment (g : ℂ → ℂ) (n : ℤ) := circleAverage (fun z : ℂ => z^(-n)*g z) 0

theorem circleMoment_eq {g : ℂ → ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hg : ∀ z ∈ closedBall (0:ℂ) R \ ball 0 r, DifferentiableAt ℂ g z) (n : ℤ) :
    circleMoment g n R = circleMoment g n r := by
  have hd {z : ℂ} (hz : z ∈ closedBall (0:ℂ) R \ ball 0 r) :
      DifferentiableAt ℂ (fun z : ℂ => z^(-n)*g z) z := by
    have hne : z ≠ 0 := by rintro rfl; exact hz.2 (mem_ball_self hr)
    exact ((differentiableAt_id.zpow (Or.inl hne))).mul (hg z hz)
  rw [circleMoment,circleAverage_eq_circleIntegral (hr.trans_le hrR).ne',
    circleAverage_eq_circleIntegral hr.ne']
  congr 1
  apply Complex.circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable
    hr hrR (s := ∅) countable_empty (fun _ hz => (hd hz).continuousAt.continuousWithinAt)
  exact fun _ hz => hd ⟨ball_subset_closedBall hz.1.1, fun h => hz.1.2 (ball_subset_closedBall h)⟩

theorem circleMoment_norm {g : ℂ → ℂ} {r M : ℝ} (hr : 0 < r)
    (hg : ∀ z : ℂ, ‖z‖ = r → ‖g z‖ ≤ M) (n : ℤ) :
    ‖circleMoment g n r‖ ≤ r^(-n)*M := by
  rw [circleMoment,circleAverage_def,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 2*π) (C := r^(-n)*M) (f := fun θ => (circleMap 0 r θ)^(-n)*g (circleMap 0 r θ))
    (fun θ _ => by
      have hnorm : ‖circleMap 0 r θ‖ = r := by simp [hr.le]
      rw [norm_mul,norm_zpow,hnorm]
      exact mul_le_mul_of_nonneg_left (hg _ hnorm) (zpow_nonneg hr.le _))
  rw [sub_zero,abs_of_pos (by positivity)] at h
  apply (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq
  field_simp

local instance periodPositive : Fact (0 < 2*π) := ⟨by positivity⟩

def onUnitCircle (g : ℂ → ℂ) (x : AddCircle (2*π)) : ℂ := g (toCircle x)

theorem circleMoment_fourier (g : ℂ → ℂ) (n : ℤ) :
    fourierCoeff (onUnitCircle g) n = circleMoment g n 1 := by
  rw [fourierCoeff_eq_intervalIntegral _ _ 0,circleMoment,circleAverage_def,zero_add,one_div]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  have h : ((toCircle (θ : AddCircle (2*π))):ℂ) = circleMap 0 1 θ := by
    rw [toCircle_apply_mk,div_self (by positivity : (2*π:ℝ) ≠ 0),one_mul,Circle.coe_exp]
    simp [circleMap]
  simp only [fourier_apply,toCircle_zsmul,Circle.coe_zpow,smul_eq_mul,onUnitCircle,h]

end SphericalLogEnergy.Gauss

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CellGeometry
import ChartMetric
import MetricTransfer
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

noncomputable section
namespace SphericalLogEnergy
open Real Set MeasureTheory

def gnomonicRadius (ρ u : ℝ) := 2*ρ*u/(1-u^2)
def gnomonicSlope (ρ u : ℝ) := 2*ρ*(1+u^2)/(1-u^2)^2
def gnomonicFactor (ρ r : ℝ) := sqrt (1+r^2/ρ^2)

theorem gnomonic_norm {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖gnomonic ρ z‖ = gnomonicRadius ρ ‖z‖ := by
  have hp : 0 < 1-‖z‖^2 := by
    nlinarith [mul_pos (sub_pos.mpr hz) (by positivity : 0 < 1+‖z‖)]
  rw [gnomonic,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos (by positivity) hp)]
  unfold gnomonicRadius
  ring

private theorem inner_disk_den {u : ℝ} (hu : u ∈ Ico 0 1) : 0 < 1-u^2 := by
  nlinarith [mul_pos (sub_pos.mpr hu.2) (by linarith [hu.1] : 0 < 1+u)]

theorem hasDerivAt_gnomonicRadius (ρ : ℝ) {u : ℝ} (hu : u ∈ Ico 0 1) :
    HasDerivAt (gnomonicRadius ρ) (gnomonicSlope ρ u) u := by
  have hp := inner_disk_den hu
  apply (((hasDerivAt_id u).const_mul (2*ρ)).div
    (((hasDerivAt_id u).pow 2).const_sub 1) hp.ne').congr_deriv
  dsimp [gnomonicSlope]
  ring

theorem gnomonicFactor_eq {ρ u : ℝ} (hρ : 0 < ρ) (hu : u ∈ Ico 0 1) :
    gnomonicFactor ρ (gnomonicRadius ρ u) = (1+u^2)/(1-u^2) := by
  have hp := inner_disk_den hu
  unfold gnomonicFactor
  apply (sqrt_eq_iff_eq_sq (by positivity) (div_nonneg (by positivity) hp.le)).mpr
  unfold gnomonicRadius
  field_simp
  <;> ring

theorem gnomonic_area_factors {ρ u : ℝ} (hρ : 0 < ρ) (hu : u ∈ Ico 0 1) :
    let r := gnomonicRadius ρ u
    let a := gnomonicFactor ρ r
    (2/(1+u^2))/gnomonicSlope ρ u = 1/(ρ*a^2) ∧
    (2/(1+u^2))*u = r/(ρ*a) ∧
    (2/(1+u^2))^2*u = r/(ρ^2*a^3)*gnomonicSlope ρ u := by
  dsimp only
  rw [gnomonicFactor_eq hρ hu]
  have hp := inner_disk_den hu
  have hc : (1+u^2) ≠ 0 := by positivity
  unfold gnomonicRadius gnomonicSlope
  constructor
  · field_simp <;> ring
  constructor <;> field_simp <;> ring

/-- Radial change of variables for every continuous test on a clipped ray. -/
theorem gnomonic_area_integral {ρ U : ℝ} (hρ : 0 < ρ) (hU : U ∈ Ico 0 1)
    (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ u in (0:ℝ)..U, f (gnomonicRadius ρ u)*(2/(1+u^2))^2*u) =
      ∫ r in (0:ℝ)..gnomonicRadius ρ U, f r*r/(ρ^2*(gnomonicFactor ρ r)^3) := by
  have hu {u : ℝ} (h : u ∈ uIcc 0 U) : u ∈ Ico 0 1 := by
    rw [uIcc_of_le hU.1] at h
    exact ⟨h.1,h.2.trans_lt hU.2⟩
  have hc : ContinuousOn (gnomonicSlope ρ) (uIcc 0 U) := by
    unfold gnomonicSlope
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    exact fun x hx => pow_ne_zero _ (inner_disk_den (hu hx)).ne'
  have hg : Continuous (fun r : ℝ => f r*r/(ρ^2*(gnomonicFactor ρ r)^3)) := by
    apply (hf.mul continuous_id).div
    · unfold gnomonicFactor
      fun_prop
    · intro r
      unfold gnomonicFactor
      exact mul_ne_zero (pow_ne_zero _ hρ.ne') (pow_ne_zero _ (Real.sqrt_pos.mpr (by positivity)).ne')
  have h := intervalIntegral.integral_comp_mul_deriv (fun x hx => hasDerivAt_gnomonicRadius ρ (hu hx)) hc hg
  rw [show gnomonicRadius ρ 0 = 0 by simp [gnomonicRadius]] at h
  rw [← h]
  apply intervalIntegral.integral_congr
  intro u hx
  dsimp only [Function.comp_apply]
  rw [mul_assoc, (gnomonic_area_factors hρ (hu hx)).2.2]
  ring

end SphericalLogEnergy

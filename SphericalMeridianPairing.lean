/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphericalAreaIntrinsic
import SphericalGreen
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.PolarCoord

noncomputable section
open MeasureTheory Set Filter Real Complex
open scoped Topology NNReal InnerProductSpace
namespace SphericalLogEnergy

private def weight (r : ℝ) := (1+r^2)⁻¹
private def radialArea (r : ℝ) := 2*r/(1+r^2)^2

private theorem weight_derivative (r : ℝ) : HasDerivAt weight (-radialArea r) r := by
  have h : HasDerivAt (fun t : ℝ => 1+t^2) (2*r) r := by simpa using ((hasDerivAt_id r).pow 2).const_add 1
  change HasDerivAt (fun t : ℝ => (1+t^2)⁻¹) _ r
  exact (h.inv (by positivity : 1+r^2 ≠ 0)).congr_deriv (by dsimp [radialArea]; ring)

private theorem radialArea_dominated (r : ℝ) : ‖radialArea r‖ ≤ weight r := by
  have hp : 0 < 1+r^2 := by positivity
  simp only [radialArea,weight,Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_nonneg (sq_nonneg (1+r^2))]
  field_simp
  nlinarith [sq_nonneg (|r|-1),sq_abs r]

/-- Exact radial integration by parts, retaining the endpoint at the charged pole
and allowing a merely Lipschitz test. -/
theorem radial_lipschitz_green {F : ℝ → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F)
    (hB : ∃ B, ∀ t, ‖F t‖ ≤ B) :
    (∫ r in Ioi (0:ℝ), -(1+r^2)⁻¹ * deriv F r) =
      F 0 - ∫ r in Ioi (0:ℝ), (2*r/(1+r^2)^2)*F r := by
  obtain ⟨B,hB⟩ := hB
  have wC : ContDiff ℝ 1 weight := by
    unfold weight
    exact (contDiff_const.add (contDiff_id.pow 2)).inv (fun r => (show 1+r^2 ≠ 0 by positivity))
  have wa : Integrable weight := integrable_inv_one_add_sq
  have rc : Continuous radialArea := (continuous_const.mul continuous_id).div
    ((continuous_const.add (continuous_id.pow 2)).pow 2) (fun r => (show (1+r^2)^2 ≠ 0 by positivity))
  have ra : Integrable radialArea := wa.mono' rc.aestronglyMeasurable (.of_forall radialArea_dominated)
  have hi : Integrable (fun r => -weight r * deriv F r) := wa.neg.mul_bdd
    (measurable_deriv _).aestronglyMeasurable (.of_forall fun _ => norm_deriv_le_of_lipschitz hF)
  have hj : Integrable (fun r => radialArea r * F r) :=
    ra.mul_bdd hF.continuous.aestronglyMeasurable (.of_forall hB)
  have he (R : ℝ) : (∫ r in (0:ℝ)..R, -weight r * deriv F r) =
      F 0 - weight R*F R - ∫ r in (0:ℝ)..R, radialArea r * F r := by
    have h := (wC.contDiffOn.absolutelyContinuousOnInterval).integral_mul_deriv_eq_deriv_mul
      (hF.lipschitzOnWith.absolutelyContinuousOnInterval (a := 0) (b := R))
    simp_rw [(weight_derivative _).deriv,neg_mul,intervalIntegral.integral_neg] at h
    simp [weight] at h
    simp_rw [neg_mul,intervalIntegral.integral_neg]
    dsimp only [weight]
    linarith
  have wt : Tendsto weight atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop (by decide : 2≠0)))
  have ht : Tendsto (fun r => weight r*F r) atTop (𝓝 0) :=
    squeeze_zero_norm (a := fun r => weight r*B) (fun r => by
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ weight r by dsimp [weight]; positivity)]
      exact mul_le_mul_of_nonneg_left (hB r) (by dsimp [weight]; positivity))
      (by simpa using wt.mul_const B)
  have lhs := intervalIntegral_tendsto_integral_Ioi 0 hi.integrableOn (tendsto_id (α := ℝ))
  have rhs := (tendsto_const_nhds (x := F 0) |>.sub ht).sub
    (intervalIntegral_tendsto_integral_Ioi 0 hj.integrableOn (tendsto_id (α := ℝ)))
  simpa [sub_zero,weight,radialArea] using tendsto_nhds_unique lhs (rhs.congr fun r => (he r).symm)

end SphericalLogEnergy

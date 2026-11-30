/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ChartBackground
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

noncomputable section
open Metric Filter Set Real MeasureTheory
open scoped Topology Laplacian NNReal
namespace SphericalLogEnergy

/-- The opposite stereographic coordinate has transition `z ↦ z⁻¹`. Its origin
is the point at infinity of the first coordinate. -/
def oppositeChart (p : Point) (z : ℂ) : Point := if z = 0 then p else chartPoint p z⁻¹

@[simp] theorem oppositeChart_zero (p : Point) : oppositeChart p 0 = p := by simp [oppositeChart]

theorem chartPoint_ne_pole (p : Point) (z : ℂ) : chartPoint p z ≠ p := by
  apply dist_pos.mp
  rw [chartPoint_dist_pole]
  exact div_pos (by norm_num) (chartScale_pos z)

private theorem scale_inv {z : ℂ} (hz : z ≠ 0) : chartScale z⁻¹ = chartScale z / ‖z‖ := by
  apply (sq_eq_sq₀ (chartScale_pos _).le (div_nonneg (chartScale_pos z).le (norm_nonneg z))).mp
  rw [chartScale_sq,div_pow,chartScale_sq,norm_inv]
  field_simp [norm_ne_zero_iff.mpr hz]
  <;> ring

private theorem inv_sub_norm {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    ‖z⁻¹ - w⁻¹‖ = ‖z-w‖ / (‖z‖*‖w‖) := by
  rw [show z⁻¹-w⁻¹ = -(z-w)/(z*w) by field_simp; ring,norm_div,norm_mul,norm_neg]

/-- The second coordinate has exactly the same chord metric as the first. -/
theorem oppositeChart_dist (p : Point) (z w : ℂ) :
    dist (oppositeChart p z) (oppositeChart p w) = dist (chartPoint p z) (chartPoint p w) := by
  by_cases hz : z = 0 <;> by_cases hw : w = 0
  · simp [hz,hw]
  · subst z
    rw [oppositeChart_zero,oppositeChart,if_neg hw,dist_comm,chartPoint_dist_pole,chartPoint_dist,
      scale_inv hw]
    simp [chartScale,norm_neg]
    field_simp
  · subst w
    rw [oppositeChart_zero,oppositeChart,if_neg hz,chartPoint_dist_pole,chartPoint_dist,scale_inv hz]
    simp [chartScale]
    field_simp
  · rw [oppositeChart,if_neg hz,oppositeChart,if_neg hw,chartPoint_dist,chartPoint_dist,scale_inv hz,
      scale_inv hw,inv_sub_norm hz hw]
    field_simp [norm_ne_zero_iff.mpr hz,norm_ne_zero_iff.mpr hw,(chartScale_pos z).ne',(chartScale_pos w).ne']
    <;> ring

theorem oppositeChart_dist_pole (p : Point) (z : ℂ) :
    dist (oppositeChart p z) (-p) = dist (chartPoint p z) p := by
  by_cases hz : z = 0
  · subst z; rw [oppositeChart_zero,chartPoint_zero,dist_comm]
  · rw [oppositeChart,if_neg hz,← chartPoint_zero p,chartPoint_dist,chartPoint_dist_pole,scale_inv hz]
    simp [chartScale,norm_inv]
    field_simp [norm_ne_zero_iff.mpr hz]

private theorem chart_scale_ge_one (z : ℂ) : 1 ≤ chartScale z := by
  dsimp [chartScale]
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖z‖])

theorem chartPoint_lipschitz (p : Point) : LipschitzWith 2 (chartPoint p) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  rw [chartPoint_dist,dist_eq_norm]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have h := one_le_mul_of_one_le_of_one_le (chart_scale_ge_one z) (chart_scale_ge_one w)
  norm_cast
  exact div_le_self (by norm_num) h

theorem oppositeChart_lipschitz (p : Point) : LipschitzWith 2 (oppositeChart p) :=
  LipschitzWith.of_dist_le_mul fun z w => (oppositeChart_dist p z w).trans_le ((chartPoint_lipschitz p).dist_le_mul z w)

private def areaWeight (z : ℂ) : ℝ≥0 := ⟨chartAreaDensity z, sq_nonneg _⟩

theorem chartAreaDensity_continuous : Continuous chartAreaDensity := by
  unfold chartAreaDensity
  exact (continuous_const.div (continuous_const.add (continuous_norm.pow 2))
    (fun z => (show 1+‖z‖^2 ≠ 0 by positivity))).pow 2

theorem chartAreaDensity_integrable : Integrable chartAreaDensity := by
  rw [show chartAreaDensity = fun z => 2*PlanarLogPole.logLaplacianKernel 1 z from funext chartAreaDensity_eq]
  exact PlanarLogPole.logLaplacianKernel_one_integrable.const_mul 2

/-- Physical area on the unit sphere from the conformal stereographic metric. -/
def sphereArea (p : Point) : Measure Point := Measure.map (chartPoint p)
  (volume.withDensity (fun z : ℂ => (areaWeight z : ENNReal)))

theorem integral_sphereArea (p : Point) {f : Point → ℝ} (hf : Measurable f) :
    (∫ y, f y ∂sphereArea p) = ∫ z, chartAreaDensity z * f (chartPoint p z) := by
  rw [sphereArea,integral_map (chartPoint_lipschitz p).continuous.measurable.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul (f := areaWeight) chartAreaDensity_continuous.measurable.subtype_mk]
  rfl

/-- Inversion of the complex chart preserves the physical area integral. -/
theorem inversion_area_integral (f : ℂ → ℝ) :
    (∫ z, chartAreaDensity z*f z) = ∫ z : ℂ, chartAreaDensity z*f z⁻¹ := by
  simpa [switchPole] using switchPole_integral 0 f

theorem opposite_integral_sphereArea (p : Point) {f : Point → ℝ} (hf : Measurable f) :
    (∫ y, f y ∂sphereArea p) = ∫ z, chartAreaDensity z * f (oppositeChart p z) := by
  rw [integral_sphereArea p hf,inversion_area_integral]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne (0:ℂ)] with z hz
  simp [oppositeChart,hz]

/-- The conformal sphere area has the required normalization. -/
theorem sphereArea_total (p : Point) : (sphereArea p).real univ = 4*π := by
  simpa using (integral_sphereArea p (f := fun _ => (1:ℝ)) measurable_const).trans
    (by simpa using chart_total_area)

end SphericalLogEnergy

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ChartGreen
import ChartTransition

noncomputable section
namespace SphericalLogEnergy
open Set Real Filter MeasureTheory PlanarLogPole
open scoped Topology

private def meanRadial (r : ℝ) := 2*log (1+r^2)/(1+r^2)^2

private theorem meanRadial_integral :
    IntegrableOn (fun r : ℝ => r*meanRadial r) (Ioi 0) ∧
    (∫ r in Ioi (0:ℝ), r*meanRadial r) = 1 := by
  let F (r : ℝ) := -(log (1+r^2)+1)/(1+r^2)
  have hD (r : ℝ) : HasDerivAt F (r*meanRadial r) r := by
    have hu : HasDerivAt (fun t : ℝ => 1+t^2) (2*r) r := by
      simpa using ((hasDerivAt_id r).pow 2).const_add 1
    have hn : 1+r^2 ≠ 0 := by positivity
    apply ((((hu.log hn).add_const 1).neg).div hu hn).congr_deriv
    simp only [Pi.neg_apply,Pi.add_apply,meanRadial]
    field_simp
    <;> ring
  have hpos (r : ℝ) (hr : r ∈ Ioi 0) : 0 ≤ r*meanRadial r :=
    mul_nonneg hr.le (div_nonneg (mul_nonneg (by norm_num) (log_nonneg (by nlinarith [sq_nonneg r]))) (sq_nonneg _))
  have ht : Tendsto (fun r : ℝ => 1+r^2) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop (by decide))
  have hlog : Tendsto (fun v : ℝ => log v/v) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h := ((hlog.add (tendsto_inv_atTop_zero (𝕜 := ℝ))).neg).comp ht
    simpa [F,Function.comp_def,neg_div,add_div,one_div] using h
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' (fun r _ => hD r) hpos hlim, by
    simpa [F] using integral_Ioi_of_hasDerivAt_of_nonneg' (fun r _ => hD r) hpos hlim⟩

private theorem density_smoothLog (z : ℂ) : chartAreaDensity z*smoothLog 1 z = meanRadial ‖z‖ := by
  unfold chartAreaDensity smoothLog meanRadial
  simp only [one_pow,div_pow]
  ring

private theorem smoothLog_mass :
    Integrable (fun z : ℂ => chartAreaDensity z*smoothLog 1 z) ∧
    (∫ z : ℂ, chartAreaDensity z*smoothLog 1 z) = 2*π := by
  simp_rw [density_smoothLog]
  constructor
  · rw [integrable_fun_norm_addHaar]
    simpa [Complex.finrank_real_complex,smul_eq_mul] using meanRadial_integral.1
  · rw [integral_fun_norm_addHaar (volume : Measure ℂ) meanRadial]
    have hm : (volume : Measure ℂ).real (Metric.ball 0 1) = π := by simp [Measure.real]
    simp [Complex.finrank_real_complex,smul_eq_mul,hm,meanRadial_integral.2]

theorem chart_mean_pole (p : Point) :
    (∫ z : ℂ, chartAreaDensity z*(-log (dist (chartPoint p z) p))) = 4*π*(1/2-log 2) := by
  have hi : Integrable chartAreaDensity := by
    rw [show chartAreaDensity = fun z => 2*logLaplacianKernel 1 z by funext z; exact chartAreaDensity_eq z]
    exact logLaplacianKernel_one_integrable.const_mul 2
  simp_rw [chartLogKernel_pole, mul_sub]
  rw [integral_sub smoothLog_mass.1 (hi.mul_const _),integral_mul_const,chart_total_area,smoothLog_mass.2]
  ring

/-- Every physical site has the same logarithmic mean in any fixed chart.
The density integrates to 4π and is the square of the local chord multiplier. -/
theorem chart_uniform_log_potential (p y : Point) :
    (∫ z : ℂ, chartAreaDensity z*(-log (dist (chartPoint p z) y))) = 4*π*(1/2-log 2) := by
  by_cases hy : y = p
  · simpa [hy] using chart_mean_pole p
  obtain ⟨w,rfl⟩ := exists_chartPoint p y hy
  rw [← chart_mean_pole p, switchPole_integral w (fun u => -log (dist (chartPoint p u) p))]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne w] with z hz
  rw [switchPole_chord p w hz]

end SphericalLogEnergy

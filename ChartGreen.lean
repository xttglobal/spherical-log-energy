/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EnergyMinimum
import ChartMetric
import PlanarLogPole

noncomputable section
namespace SphericalLogEnergy

open Real MeasureTheory InnerProductSpace PlanarLogPole Filter Set
open scoped Laplacian

theorem chartAreaDensity_eq (z : ℂ) : chartAreaDensity z = 2*logLaplacianKernel 1 z := by
  simp [chartAreaDensity, logLaplacianKernel, div_pow] <;> ring

theorem chart_total_area : (∫ z : ℂ, chartAreaDensity z) = 4*π := by
  simp_rw [chartAreaDensity_eq]
  rw [integral_const_mul, integral_logLaplacianKernel_one]
  ring

private theorem log_chartScale (z : ℂ) : log (chartScale z) = smoothLog 1 z := by
  rw [chartScale,log_sqrt (by positivity)]
  simp [smoothLog] <;> ring

theorem chartLogKernel (p : Point) {z w : ℂ} (hne : z ≠ w) :
    -log (dist (chartPoint p z) (chartPoint p w)) =
      -log ‖z-w‖+smoothLog 1 z+(smoothLog 1 w-log 2) := by
  have h1 := chartScale_pos z
  have h2 := chartScale_pos w
  rw [chartPoint_dist,log_mul (by positivity) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)),
    log_div (by norm_num) (mul_ne_zero (chartScale_pos _).ne' (chartScale_pos _).ne'),
    log_mul (chartScale_pos _).ne' (chartScale_pos _).ne', log_chartScale,log_chartScale]
  ring

theorem chartLogKernel_pole (p : Point) (z : ℂ) :
    -log (dist (chartPoint p z) p) = smoothLog 1 z-log 2 := by
  rw [chartPoint_dist_pole,log_div (by norm_num) (chartScale_pos _).ne',log_chartScale]
  ring

private theorem smooth_background_test (c : ℝ) {ψ : ℂ → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hK : HasCompactSupport ψ) :
    (∫ z : ℂ, (smoothLog 1 z+c)*(Δ ψ) z) = (∫ z : ℂ, ψ z*chartAreaDensity z)/2 := by
  have h := integral_mul_laplacian (f := fun z : ℂ => smoothLog 1 z+c)
    ((contDiff_smoothLog (by norm_num : (0:ℝ)<1)).add contDiff_const) hψ hK
  change (∫ z : ℂ, (smoothLog 1 z+c)*(Δ ψ) z) = _ at h
  rw [h, ← integral_div]
  apply integral_congr_ae
  filter_upwards with z
  change ψ z*(Δ (smoothLog 1+fun _ : ℂ => c)) z = _
  rw [(contDiff_smoothLog (by norm_num : (0:ℝ)<1)).contDiffAt.laplacian_add contDiffAt_const,
      laplacian_const]
  simp only [Pi.add_apply, Pi.zero_apply, add_zero, laplacian_smoothLog (by norm_num : (0:ℝ)<1),
    chartAreaDensity_eq, logLaplacianKernel]
  ring

/-- Distributional Green equation for the physical spherical logarithmic
kernel with both points in a chart. The planar Laplacian on the test is the
conformal expression for the spherical Laplacian times the area density. -/
theorem chartLogKernel_weak (p : Point) (w : ℂ) {ψ : ℂ → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hK : HasCompactSupport ψ) :
    (∫ z : ℂ, -log (dist (chartPoint p z) (chartPoint p w))*(Δ ψ) z) =
      (∫ z : ℂ, ψ z*chartAreaDensity z)/2-2*π*ψ w := by
  let c := smoothLog 1 w-log 2
  have hc := continuous_test_laplacian hψ
  have hk := compactSupport_test_laplacian hψ hK
  have hi := integrable_logPole_mul_test w hc hk
  have hb : Integrable (fun z : ℂ => (smoothLog 1 z+c)*(Δ ψ) z) :=
    (((contDiff_smoothLog (by norm_num : (0:ℝ)<1)).continuous.add continuous_const).mul hc).integrable_of_hasCompactSupport hk.mul_left
  calc
    _ = ∫ z : ℂ, (smoothLog 1 z+c)*(Δ ψ) z-log ‖z-w‖*(Δ ψ) z := by
      apply integral_congr_ae
      filter_upwards [volume.ae_ne w] with z hz
      rw [chartLogKernel p hz]
      dsimp only [c]
      ring
    _ = _ := by rw [integral_sub hb hi,smooth_background_test _ hψ hK,integral_log_laplacian_pole hψ hK]

theorem chartLogKernel_weak_pole (p : Point) {ψ : ℂ → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hK : HasCompactSupport ψ) :
    (∫ z : ℂ, -log (dist (chartPoint p z) p)*(Δ ψ) z) =
      (∫ z : ℂ, ψ z*chartAreaDensity z)/2 := by
  simp_rw [chartLogKernel_pole,sub_eq_add_neg]
  exact smooth_background_test _ hψ hK

end SphericalLogEnergy

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphericalAreaAtlas
import SphericalPotential
import Calibration
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
open Metric Filter Set Real MeasureTheory InnerProductSpace
open scoped Topology Laplacian NNReal
namespace SphericalLogEnergy

private def cut : ContDiffBump (0 : ℂ) := ⟨1,2,by norm_num,by norm_num⟩

/-- The second half of a stereographic partition of unity. -/
private def otherCut (z : ℂ) : ℝ := if z = 0 then 1 else 1-cut z⁻¹

private theorem otherCut_near_zero : otherCut =ᶠ[𝓝 (0:ℂ)] fun _ => 1 := by
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) (show (0:ℝ)<1/2 by norm_num)] with z hz
  by_cases h : z=0
  · simp [otherCut,h]
  have hn := norm_pos_iff.mpr h
  have hlt : ‖z‖ < 1/2 := by simpa using hz
  have hc : cut z⁻¹ = 0 := cut.zero_of_le_dist (by
    change (2:ℝ) ≤ dist z⁻¹ 0
    rw [dist_zero_right,norm_inv,le_inv_comm₀ (by norm_num) hn]
    linarith)
  simp [otherCut,h,hc]

private theorem otherCut_smooth : ContDiff ℝ 2 otherCut := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z=0
  · subst z; exact contDiffAt_const.congr_of_eventuallyEq otherCut_near_zero
  · have hc : ContDiffAt ℝ 2 (fun _ : ℂ => (1:ℝ)) z := contDiffAt_const
    apply (hc.sub (cut.contDiffAt.comp z (contDiffAt_inv ℝ hz))).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hz] with w hw
    simp [otherCut,hw]

private theorem otherCut_compact : HasCompactSupport otherCut := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℂ) 1)
  intro z hz
  by_contra h
  have hn : 1 < ‖z‖ := by simpa using h
  have h0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hc : cut z⁻¹ = 1 := cut.one_of_mem_closedBall (by
    change dist z⁻¹ 0 ≤ (1:ℝ)
    rw [dist_zero_right,norm_inv]
    exact inv_le_one_of_one_le₀ hn.le)
  exact hz (by simp [otherCut,h0,hc])

private def firstTest (p : Point) (f : Point → ℝ) (z : ℂ) := cut z*f (chartPoint p z)
private def secondTest (p : Point) (f : Point → ℝ) (z : ℂ) := otherCut z*f (oppositeChart p z)

private theorem partition_eval (p : Point) (f : Point → ℝ) {z : ℂ} (hz : z ≠ 0) :
    firstTest p f z + secondTest p f z⁻¹ = f (chartPoint p z) := by
  simp [firstTest,secondTest,otherCut,oppositeChart,hz]
  ring

private theorem zero_firstTest (p : Point) (f : Point → ℝ) : firstTest p f 0 = f (-p) := by
  have h : cut 0 = 1 := cut.one_of_mem_closedBall (by simp [cut])
  simp [firstTest,h,chartPoint_zero]

private theorem zero_secondTest (p : Point) (f : Point → ℝ) : secondTest p f 0 = f p := by
  simp [secondTest,otherCut]

private theorem smooth_pairing_area (p : Point) {f : Point → ℝ} (hf : Continuous f) :
    (∫ z, firstTest p f z * chartAreaDensity z) + (∫ z, secondTest p f z * chartAreaDensity z) =
      ∫ y, f y ∂sphereArea p := by
  have h₁ : Integrable (fun z => chartAreaDensity z * firstTest p f z) :=
    (chartAreaDensity_continuous.mul (cut.continuous.mul (hf.comp (chartPoint_lipschitz p).continuous))).integrable_of_hasCompactSupport
      cut.hasCompactSupport.mul_right.mul_left
  have hc : Continuous (secondTest p f) := otherCut_smooth.continuous.mul (hf.comp (oppositeChart_lipschitz p).continuous)
  have hk : HasCompactSupport (secondTest p f) := otherCut_compact.mul_right
  obtain ⟨C,hC⟩ := (hk.norm.isCompact_range hc.norm).bddAbove
  have h₃ : Integrable (fun z : ℂ => chartAreaDensity z * secondTest p f z⁻¹) :=
    chartAreaDensity_integrable.mul_bdd (hc.measurable.comp measurable_inv).aestronglyMeasurable
      (.of_forall fun z => hC (mem_range_self (f := fun w => ‖secondTest p f w‖) z⁻¹))
  rw [integral_sphereArea p hf.measurable]
  simp_rw [mul_comm _ (chartAreaDensity _)]
  rw [inversion_area_integral (secondTest p f),← integral_add h₁ h₃]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne (0:ℂ)] with z hz
  rw [← mul_add,partition_eval p f hz]

/-- Action of the spherical Laplacian on a locally integrable potential, using a
smooth compactly supported partition of unity in two conformal coordinates.
In dimension two the area density cancels the conformal Laplacian multiplier. -/
def sphericalWeakLaplacian (p : Point) (u f : Point → ℝ) : ℝ :=
  (∫ z : ℂ, u (chartPoint p z)*(Δ (firstTest p f)) z) +
  (∫ z : ℂ, u (oppositeChart p z)*(Δ (secondTest p f)) z)

private def localPair (c : ℂ → Point) (x : Point) (φ : ℂ → ℝ) :=
  ∫ z, -log (dist (c z) x) * (Δ φ) z

private theorem opposite_weak (p : Point) (w : ℂ) {φ : ℂ → ℝ}
    (hs : ContDiff ℝ 2 φ) (hk : HasCompactSupport φ) :
    localPair (oppositeChart p) (oppositeChart p w) φ =
      (∫ z, φ z*chartAreaDensity z)/2 - 2*π*φ w := by
  unfold localPair
  simp_rw [oppositeChart_dist]
  exact chartLogKernel_weak p w hs hk

private theorem opposite_weak_pole (p : Point) {φ : ℂ → ℝ}
    (hs : ContDiff ℝ 2 φ) (hk : HasCompactSupport φ) :
    localPair (oppositeChart p) (-p) φ = (∫ z, φ z*chartAreaDensity z)/2 := by
  unfold localPair
  simp_rw [oppositeChart_dist_pole]
  exact chartLogKernel_weak_pole p hs hk

/-- The distributional equation on the entire physical sphere for every C² test
in this two-chart atlas. No support or rotational symmetry is imposed on the test. -/
theorem spherical_green (p x : Point) {f : Point → ℝ} (hf : Continuous f)
    (h₁ : ContDiff ℝ 2 (f ∘ chartPoint p)) (h₂ : ContDiff ℝ 2 (f ∘ oppositeChart p)) :
    sphericalWeakLaplacian p (fun y => -log (dist y x)) f =
      (∫ y, f y ∂sphereArea p)/2 - 2*π*f x := by
  have hA : ContDiff ℝ 2 (firstTest p f) := cut.contDiff.mul h₁
  have hB : ContDiff ℝ 2 (secondTest p f) := otherCut_smooth.mul h₂
  have sA : HasCompactSupport (firstTest p f) := cut.hasCompactSupport.mul_right
  have sB : HasCompactSupport (secondTest p f) := otherCut_compact.mul_right
  change localPair (chartPoint p) x _ + localPair (oppositeChart p) x _ = _
  rw [← smooth_pairing_area p hf]
  by_cases hx : x = p
  · subst x
    have a : localPair (chartPoint p) p _ = _ := chartLogKernel_weak_pole p hA sA
    have b := opposite_weak p 0 hB sB
    rw [oppositeChart_zero,zero_secondTest] at b
    rw [a,b]
    ring
  obtain ⟨w,rfl⟩ := exists_chartPoint p x hx
  have a : localPair (chartPoint p) (chartPoint p w) _ = _ := chartLogKernel_weak p w hA sA
  rw [a]
  by_cases hw : w = 0
  · subst w
    rw [zero_firstTest,chartPoint_zero,opposite_weak_pole p hB sB]
    ring
  · have e : oppositeChart p w⁻¹ = chartPoint p w := by simp [oppositeChart,hw]
    have b := opposite_weak p w⁻¹ hB sB
    rw [e] at b
    rw [b,← partition_eval p f hw]
    ring

private theorem chart_integrable_kernel (p x : Point) {g : ℂ → ℝ} (hg : Continuous g)
    (hk : HasCompactSupport g) : Integrable (fun z => -log (dist (chartPoint p z) x)*g z) := by
  have hs := (PlanarLogPole.contDiff_smoothLog (by norm_num : (0:ℝ)<1)).continuous
  by_cases hx : x=p
  · subst x
    simp_rw [chartLogKernel_pole]
    exact ((hs.sub continuous_const).mul hg).integrable_of_hasCompactSupport hk.mul_left
  obtain ⟨w,rfl⟩ := exists_chartPoint p x hx
  have hb : Integrable (fun z : ℂ => (PlanarLogPole.smoothLog 1 z + (PlanarLogPole.smoothLog 1 w-log 2))*g z) :=
    ((hs.add continuous_const).mul hg).integrable_of_hasCompactSupport hk.mul_left
  apply (hb.sub (PlanarLogPole.integrable_logPole_mul_test w hg hk)).congr
  filter_upwards [volume.ae_ne w] with z hz
  rw [chartLogKernel p hz]
  dsimp
  ring

private theorem opposite_integrable_kernel (p x : Point) {g : ℂ → ℝ} (hg : Continuous g)
    (hk : HasCompactSupport g) : Integrable (fun z => -log (dist (oppositeChart p z) x)*g z) := by
  by_cases hp : x=p
  · subst x
    have he (z : ℂ) : dist (oppositeChart p z) p = dist (chartPoint p z) (chartPoint p 0) := by
      simpa only [oppositeChart_zero] using oppositeChart_dist p z 0
    simp_rw [he]
    exact chart_integrable_kernel p _ hg hk
  obtain ⟨w,rfl⟩ := exists_chartPoint p x hp
  by_cases hw : w = 0
  · subst w
    simp_rw [chartPoint_zero,oppositeChart_dist_pole]
    exact chart_integrable_kernel p _ hg hk
  have h (z : ℂ) : dist (oppositeChart p z) (chartPoint p w) =
      dist (chartPoint p z) (chartPoint p w⁻¹) := by
    simpa [oppositeChart,hw] using oppositeChart_dist p z w⁻¹
  simp_rw [h]
  exact chart_integrable_kernel p _ hg hk

/-- The finite physical configuration has the sum of its point charges and
uniform compensating area as its full distributional spherical Laplacian. -/
theorem configuration_weak_green (p : Point) {N : ℕ} (X : Configuration N) {f : Point → ℝ}
    (hf : Continuous f) (h₁ : ContDiff ℝ 2 (f ∘ chartPoint p)) (h₂ : ContDiff ℝ 2 (f ∘ oppositeChart p)) :
    sphericalWeakLaplacian p (configurationPotential X) f =
      (N:ℝ)/2 * (∫ y, f y ∂sphereArea p) - 2*π*∑ i, f (X i) := by
  have ha : ContDiff ℝ 2 (firstTest p f) := cut.contDiff.mul h₁
  have hb : ContDiff ℝ 2 (secondTest p f) := otherCut_smooth.mul h₂
  have hsa : HasCompactSupport (firstTest p f) := cut.hasCompactSupport.mul_right
  have hsb : HasCompactSupport (secondTest p f) := otherCut_compact.mul_right
  calc
    _ = ∑ i, sphericalWeakLaplacian p (fun y => -log (dist y (X i))) f := by
      unfold sphericalWeakLaplacian configurationPotential
      simp_rw [Finset.sum_mul]
      rw [integral_finsetSum _ (fun i _ => chart_integrable_kernel p (X i)
        (PlanarLogPole.continuous_test_laplacian ha) (PlanarLogPole.compactSupport_test_laplacian ha hsa)),
        integral_finsetSum _ (fun i _ => opposite_integrable_kernel p (X i)
        (PlanarLogPole.continuous_test_laplacian hb) (PlanarLogPole.compactSupport_test_laplacian hb hsb)),
        Finset.sum_add_distrib]
    _ = _ := by
      simp_rw [spherical_green p _ hf h₁ h₂,Finset.sum_sub_distrib,← Finset.mul_sum]
      simp
      ring

theorem sphere_log_mean (p x : Point) :
    (∫ y, -log (dist y x) ∂sphereArea p) = 4*π*background :=
  (integral_sphereArea p (Measurable.neg
    ((continuous_id.dist continuous_const).measurable.log))).trans (chart_uniform_log_potential p x)

theorem sphere_log_integrable (p x : Point) : Integrable (fun y => -log (dist y x)) (sphereArea p) := by
  apply Integrable.of_integral_ne_zero
  rw [sphere_log_mean]
  have hb : background < 0 := by dsimp [background]; linarith [log_two_gt_d9]
  exact mul_ne_zero (by positivity) hb.ne

/-- Exact physical mean for every finite configuration, with multiplicities. -/
theorem configuration_spherical_mean (p : Point) {N : ℕ} (X : Configuration N) :
    (∫ y, configurationPotential X y ∂sphereArea p) = 4*π*background*N := by
  unfold configurationPotential
  rw [integral_finsetSum _ (fun i _ => sphere_log_integrable p (X i))]
  simp_rw [sphere_log_mean]
  simp [mul_comm]

end SphericalLogEnergy

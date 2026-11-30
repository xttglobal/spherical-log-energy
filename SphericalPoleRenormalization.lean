/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphericalDirichletPole

noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology InnerProductSpace
namespace SphericalLogEnergy

/-- Exact Dirichlet self-interaction for a physical cap of chord radius ε. -/
theorem spherical_self_interaction (p x : Point) {ε : ℝ} (hε : 0 < ε) (hs : ε ≤ 2) :
    (∫ y, if ε ≤ dist y x then ‖poleGradient x y‖^2 else 0 ∂sphereArea p) =
      2*π*(log 2-log ε-1/2+ε^2/8) := by
  let R := √(4/ε^2-1)
  have ha : 0 ≤ 4/ε^2-1 := by
    apply sub_nonneg.mpr
    apply (le_div_iff₀ (sq_pos_of_pos hε)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (by linarith : 0 ≤ 2+ε)]
  have hR : 1+R^2 = 4/ε^2 := by dsimp [R]; rw [sq_sqrt ha]; ring
  have hc : 2/√(1+R^2) = ε := by rw [hR,sqrt_div (by norm_num),sqrt_sq hε.le]; norm_num
  have h := spherical_pole_cutoff p x (sqrt_nonneg (4/ε^2-1))
  change (∫ y, if 2/√(1+R^2) ≤ dist y x then ‖poleGradient x y‖^2 else 0 ∂sphereArea p) = _ at h
  rw [hc] at h
  rw [h,hR,log_div (by norm_num) (pow_ne_zero _ hε.ne'),log_pow,show (4:ℝ)=2^2 by norm_num,log_pow]
  field_simp
  <;> ring

/-- Subtracting the divergent logarithm leaves the negative uniform potential. -/
theorem spherical_self_renormalized (p x : Point) :
    Tendsto (fun ε : ℝ =>
      (∫ y, if ε ≤ dist y x then ‖poleGradient x y‖^2 else 0 ∂sphereArea p)/(2*π) - log ε⁻¹)
      (𝓝[>] 0) (𝓝 (-background)) := by
  have h : Tendsto (fun ε : ℝ => log 2-1/2+ε^2/8) (𝓝[>] 0) (𝓝 (-background)) := by
    have hc : Continuous (fun ε : ℝ => log 2-1/2+ε^2/8) := by fun_prop
    simpa [background] using hc.continuousAt (x := 0) |>.continuousWithinAt (s := Ioi 0) |>.tendsto
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ)<2 by norm_num))] with ε he hε
  rw [spherical_self_interaction p x he hε.le,log_inv]
  field_simp
  <;> ring

private def invWeight (r : ℝ) := 2/((1+r^2)*√(1+r^2))

private theorem invWeight_integral :
    (∫ r in Ioi (0:ℝ), r*invWeight r) = 2 := by
  let F (r : ℝ) := -2/√(1+r^2)
  have D (r : ℝ) : HasDerivAt F (r*invWeight r) r := by
    have h : HasDerivAt (fun t : ℝ => 1+t^2) (2*r) r := by simpa using ((hasDerivAt_id r).pow 2).const_add 1
    have hp : 0 < 1+r^2 := by positivity
    have hs := Real.sq_sqrt hp.le
    apply ((hasDerivAt_const r (-2)).div (h.sqrt hp.ne') (sqrt_pos.mpr hp).ne').congr_deriv
    dsimp [invWeight]
    field_simp [(sqrt_pos.mpr hp).ne',hp.ne']
    nlinarith [congrArg (fun t : ℝ => r*t) hs,congrArg (fun t : ℝ => r*t^2) hs]
  have htop : Tendsto (fun r : ℝ => 1+r^2) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop (by decide))
  have hl : Tendsto F atTop (𝓝 0) := by
    simpa [F,div_eq_mul_inv] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (tendsto_sqrt_atTop.comp htop) |>.const_mul (-2)
  have hpos (r : ℝ) (hr : r ∈ Ioi 0) : 0 ≤ r*invWeight r := mul_nonneg hr.le (by dsimp [invWeight]; positivity)
  simpa [F] using integral_Ioi_of_hasDerivAt_of_nonneg' (fun r _ => D r) hpos hl

theorem spherical_reciprocal_chord (p x : Point) :
    (∫ y, (dist y x)⁻¹ ∂sphereArea p) = 4*π := by
  rw [radial_kernel_area p x (fun t => t⁻¹) measurable_inv]
  have hw (z : ℂ) : chartAreaDensity z*(2/chartScale z)⁻¹ = invWeight ‖z‖ := by
    have h := chartScale_sq z
    change (2/(1+‖z‖^2))^2*(2/chartScale z)⁻¹ = 2/((1+‖z‖^2)*chartScale z)
    field_simp [(chartScale_pos z).ne',show 1+‖z‖^2 ≠ 0 by positivity]
    nlinarith [congrArg (fun t : ℝ => t*(1+‖z‖^2)) h]
  simp_rw [hw]
  rw [integral_fun_norm_addHaar (volume : Measure ℂ) invWeight]
  have hm : (volume : Measure ℂ).real (Metric.ball 0 1) = π := by simp [Measure.real]
  simp [Complex.finrank_real_complex,smul_eq_mul,hm,invWeight_integral]
  ring

theorem spherical_reciprocal_integrable (p x : Point) :
    Integrable (fun y => (dist y x)⁻¹) (sphereArea p) :=
  Integrable.of_integral_ne_zero (by rw [spherical_reciprocal_chord]; positivity)

end SphericalLogEnergy

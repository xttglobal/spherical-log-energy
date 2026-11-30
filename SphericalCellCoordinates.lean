/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphericalChartDifferentiation
import SphericalTrialPlacement
import ClippedCellRays

noncomputable section
open Real Set Metric
open scoped InnerProductSpace
namespace SphericalLogEnergy

def centeredCoord (x y : Point) := coordinateExtension (-x) y
def flatCoordinate (ρ : ℝ) (x y : Point) := gnomonic ρ (centeredCoord x y)
def flatDirection (z : ℂ) := ‖z‖⁻¹ • z

theorem flatDirection_unit {z : ℂ} (hz : z ≠ 0) : ‖flatDirection z‖ = 1 := by
  rw [flatDirection,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

theorem flatDirection_recovers (z : ℂ) : ‖z‖ • flatDirection z = z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [flatDirection,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz),one_smul]

theorem siteCosine_eq_inner (x y : Point) : siteCosine x y = ⟪(y:Space),(x:Space)⟫_ℝ := by
  change 1-dist (y:Space) (x:Space)^2/2 = _
  rw [dist_eq_norm,norm_sub_sq_real]
  simp [norm_eq_of_mem_sphere]
  <;> ring

theorem clip_coords {x y : Point} {ρ R : ℝ} (hy : y ∈ sphericalClip x ρ R) :
    chartPoint (-x) (centeredCoord x y) = y ∧ ‖centeredCoord x y‖ < 1 := by
  have hc : 0<siteCosine x y := lt_of_lt_of_le (one_div_pos.mpr (show 0<gnomonicFactor ρ R by unfold gnomonicFactor; positivity)) hy
  have hn : y ≠ -x := by
    rintro rfl
    rw [siteCosine_eq_inner,coe_neg_sphere,inner_neg_left,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere] at hc
    norm_num at hc
  have he := chartPoint_coordinateExtension (-x) y hn
  change chartPoint (-x) (centeredCoord x y) = y at he
  refine ⟨he,?_⟩
  have h := siteCosine_chart x (centeredCoord x y)
  rw [he] at h
  have h' := (div_pos_iff_of_pos_right (by positivity : 0<1+‖centeredCoord x y‖^2)).mp (h ▸ hc)
  nlinarith [norm_nonneg (centeredCoord x y),sq_nonneg (1-‖centeredCoord x y‖)]

theorem flatCoordinate_norm {ρ R : ℝ} (hρ : 0<ρ) {x y : Point} (hy : y ∈ sphericalClip x ρ R) :
    ‖flatCoordinate ρ x y‖ = siteRadius ρ x y := by
  obtain ⟨he,hc⟩ := clip_coords hy
  rw [flatCoordinate,gnomonic_norm hρ hc,← siteRadius_chart,he]

theorem flatCoordinate_ne_zero {ρ R : ℝ} (hρ : 0<ρ) {x y : Point} (hy : y ∈ sphericalClip x ρ R) (hne : y ≠ x) :
    flatCoordinate ρ x y ≠ 0 := by
  obtain ⟨he,hc⟩ := clip_coords hy
  have hden : 0<1-‖centeredCoord x y‖^2 := by nlinarith [mul_pos (sub_pos.mpr hc) (by positivity : 0<1+‖centeredCoord x y‖)]
  have hcoord : centeredCoord x y ≠ 0 := by
    rintro h
    apply hne
    rw [h,chartPoint_zero,neg_neg] at he
    exact he.symm
  exact smul_ne_zero (div_ne_zero (by positivity) hden.ne') hcoord

theorem flatCoordinate_cell {N : ℕ} (X : Configuration N) (i : Fin N) {y : Point} {ρ R : ℝ}
    (hρ : 0<ρ) (hR : 0≤R) (hy : y ∈ sphericalClip (X i) ρ R) (hi : y ∈ voronoiCell X i) :
    flatCoordinate ρ (X i) y ∈ clippedPlanarCell (effectiveSites X i ρ) R := by
  obtain ⟨he,hc⟩ := clip_coords hy
  apply (clipped_spherical_cell_chart X i hρ hR hc).mp
  rw [he]
  exact ⟨hy,hi⟩

private theorem gnomonic_bisector_eq (p : Point) {ρ : ℝ} (hρ : 0<ρ) {z : ℂ} (hz : ‖z‖<1) (w : ℂ)
    (he : dist (chartPoint p z) (chartPoint p 0) = dist (chartPoint p z) (chartPoint p w)) :
    2*⟪gnomonic ρ z,effectiveSite ρ w⟫_ℝ = ‖effectiveSite ρ w‖^2 := by
  have h := congrArg (fun t : ℝ => t^2) he
  rw [chord_dist_sq,chord_dist_sq] at h
  simp only [sub_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero,mul_one,norm_sub_sq_real] at h
  have hp : 0 < 1-‖z‖^2 := by nlinarith [mul_pos (sub_pos.mpr hz) (by positivity : 0<1+‖z‖)]
  have hw : (1+‖w‖^2) ≠ 0 := by positivity
  have hz' : (1+‖z‖^2) ≠ 0 := by positivity
  field_simp [hz',hw] at h
  have hx : 2*⟪z,w⟫_ℝ = (1-‖z‖^2)*‖w‖^2 := by nlinarith
  rw [gnomonic,effectiveSite,real_inner_smul_left,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  field_simp [hp.ne']
  linear_combination hx

/-- An equidistant second spherical site supplies an actual active half-plane,
including configurations that also contain antipodal pairs. -/
theorem common_cell_active_facet {N : ℕ} (X : Configuration N) {i j : Fin N} (hij : i ≠ j)
    {y : Point} {ρ R : ℝ} (hρ : 0<ρ) (hc : y ∈ sphericalClip (X i) ρ R)
    (hi : y ∈ voronoiCell X i) (hj : y ∈ voronoiCell X j) :
    ∃ a ∈ effectiveSites X i ρ, 2*⟪flatCoordinate ρ (X i) y,a⟫_ℝ = ‖a‖^2 := by
  obtain ⟨he,hz⟩ := clip_coords hc
  let z := centeredCoord (X i) y
  let p := -(X i)
  have h0 : chartPoint p 0 = X i := by simp [p,chartPoint_zero]
  have hd := le_antisymm (hi j) (hj i)
  have hne : X j ≠ p := by
    rintro h
    have hzpt : chartPoint p z = y := he
    have hh : dist (chartPoint p z) (chartPoint p 0) = dist (chartPoint p z) p := by simpa only [hzpt,h0,h] using hd
    rw [chartPoint_dist,chartPoint_dist_pole] at hh
    simp only [chartScale_zero,mul_one,sub_zero] at hh
    change ‖z‖<1 at hz
    nlinarith [mul_pos (div_pos (by norm_num : (0:ℝ)<2) (chartScale_pos z)) (sub_pos.mpr hz)]
  obtain ⟨w,hw⟩ := exists_chartPoint p (X j) hne
  refine ⟨effectiveSite ρ w,⟨w,⟨j,hij.symm,hw⟩,rfl⟩,gnomonic_bisector_eq p hρ hz w ?_⟩
  have hp : chartPoint p (centeredCoord (X i) y) = y := he
  simpa only [hp,h0,hw] using hd

end SphericalLogEnergy

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ClippedTrialApex
import SphericalTrialCut

noncomputable section
open MeasureTheory Set Metric Real Filter Finset
open scoped Topology InnerProductSpace Classical
namespace SphericalLogEnergy
open Sector

private theorem clip_pos : 0<clipRadius := by unfold clipRadius radiusSq; positivity
private theorem rho_pos {N : ℕ} (hN : 0<N) : 0<densityScale N := by unfold densityScale; positivity

theorem voronoiCell_nhds_site {N : ℕ} {X : Configuration N} (hx : Function.Injective X) (i : Fin N) :
    voronoiCell X i ∈ 𝓝 (X i) := by
  change ∀ᶠ y in 𝓝 (X i), ∀ j, dist y (X i) ≤ dist y (X j)
  apply Filter.eventually_all.mpr
  intro j
  by_cases h : i = j
  · simp [h]
  · apply Filter.Eventually.mono ((continuous_id.dist continuous_const).continuousAt.eventually_lt
      (continuous_id.dist continuous_const).continuousAt (show dist (X i) (X i) < dist (X i) (X j) by simpa using dist_pos.mpr (hx.ne h)))
    exact fun _ hh => hh.le

theorem sphericalClip_nhds_site (x : Point) {ρ R : ℝ} (hρ : 0<ρ) (hR : 0<R) : sphericalClip x ρ R ∈ 𝓝 x := by
  have hg : 1<gnomonicFactor ρ R := by unfold gnomonicFactor; exact (Real.lt_sqrt (by norm_num)).mpr (by nlinarith [div_pos (sq_pos_of_pos hR) (sq_pos_of_pos hρ)])
  have hc : Continuous (siteCosine x) := by unfold siteCosine; fun_prop
  have hs : 1/gnomonicFactor ρ R < siteCosine x x := by simpa [siteCosine,one_div] using inv_lt_one_of_one_lt₀ hg
  exact (continuousAt_const.eventually_lt hc.continuousAt hs).mono fun _ hh => hh.le

private theorem centeredCoord_self (x : Point) : centeredCoord x x=0 := by
  have he := coordinateExtension_chartPoint (-x) 0
  simpa [centeredCoord,chartPoint_zero] using he

private theorem centeredCoord_tendsto (x : Point) : Tendsto (centeredCoord x) (𝓝 x) (𝓝 (0:ℂ)) := by
  have h : ⟪((-x):Point).val,(x:Space)⟫_ℝ ≠ 1 := by norm_num [coe_neg_sphere,norm_eq_of_mem_sphere]
  have hh := (coordinateExtension_smooth (-x) h).continuousAt.comp continuous_subtype_val.continuousAt
  change Tendsto (centeredCoord x) (𝓝 x) (𝓝 (centeredCoord x x)) at hh
  rwa [centeredCoord_self] at hh

private theorem siteRadius_tendsto (x : Point) (ρ : ℝ) : Tendsto (siteRadius ρ x) (𝓝 x) (𝓝 (0:ℝ)) := by
  have hc : Continuous (siteCosine x) := by unfold siteCosine; fun_prop
  have hs : siteCosine x x=1 := by simp [siteCosine]
  have hh : ContinuousAt (siteRadius ρ x) x := by
    apply ContinuousAt.div _ hc.continuousAt (hs.trans_ne one_ne_zero)
    exact continuousAt_const.mul (continuousAt_const.sub (hc.continuousAt.pow 2)).sqrt
  simpa [siteRadius,hs] using hh.tendsto

private theorem site_log_shift (x : Point) {ρ : ℝ} (hρ : 0<ρ) :
    Tendsto (fun y : Point => -log (siteRadius ρ x y) + log (dist y x)) (𝓝[≠] x) (𝓝 (-log ρ)) := by
  have hc : Tendsto (centeredCoord x) (𝓝[≠] x) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(centeredCoord_tendsto x).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (sphericalClip_nhds_site x hρ clip_pos)] with y hy hclip
    have he := (clip_coords hclip).1
    rintro h
    rw [h,chartPoint_zero,neg_neg] at he
    exact hy he.symm
  apply ((physical_log_conversion_limit x hρ).comp hc).congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (sphericalClip_nhds_site x hρ clip_pos)] with y hy
  exact congrArg (fun v => -log (siteRadius ρ x v) + log (dist v x)) (clip_coords hy).1

/-- The actual placed trial has the same regular pole value along arbitrary
spherical approaches, including sequences that cross infinitely many rays. -/
theorem placed_spherical_pole_limit {N : ℕ} (hN : 0<N) {X : Configuration N} (hx : Function.Injective X)
    (hs : Separated X (2/sqrt N)) (i : Fin N) :
    Tendsto (fun y : Point => placedTrial hN X y + log (dist y (X i))) (𝓝[≠] (X i)) (𝓝 (coreShift-log (densityScale N))) := by
  let ρ := densityScale N
  let S := siteSet X i ρ
  let δ := min clipRadius (1/sqrt π/2)
  have hδ : 0<δ := lt_min clip_pos (by positivity)
  have hdR : δ ≤ clipRadius := min_le_left .. 
  have hsep (a : ℂ) (ha : a ∈ S) : 2*δ ≤ ‖a‖ := by
    have h := effectiveSites_separated_from_origin hN hs i a ((effectiveSites_finite ..).mem_toFinset.mp ha)
    linarith [min_le_right clipRadius (1/sqrt π/2)]
  have hin : Metric.closedBall (0:ℂ) δ ⊆ clippedPlanarCell (↑S) clipRadius := by
    have hh := clippedPlanarCell_inner_ball (S := (↑S)) (σ := 2*δ) (R := clipRadius)
      (by linarith) hsep
    simpa only [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] using hh
  have hn (a : ℂ) (ha : a ∈ S) : a ≠ 0 := by
    rintro rfl
    have h := hsep 0 ha
    simp at h
    linarith
  obtain ⟨M,hM,hB⟩ := clippedTrialRay_apex S hn hδ hdR hin
  let s := siteRadius ρ (X i)
  let l := 𝓝[≠] (X i)
  have h₀ : Tendsto s l (𝓝 0) := (siteRadius_tendsto (X i) ρ).mono_left nhdsWithin_le_nhds
  have hmaj : Tendsto (fun y => s y/clipRadius*19+(s y/δ)^2*(M+19)) l (𝓝 0) := by
    simpa using ((h₀.div_const clipRadius).mul_const 19).add (((h₀.div_const δ).pow 2).mul_const (M+19))
  have hV : Tendsto (fun y => placedTrial hN X y - singularRadial (s y)-coreShift) l (𝓝 0) := by
    apply squeeze_zero_norm' _ hmaj
    filter_upwards [mem_nhdsWithin_of_mem_nhds (voronoiCell_nhds_site hx i),
      mem_nhdsWithin_of_mem_nhds (sphericalClip_nhds_site (X i) (rho_pos hN) clip_pos),self_mem_nhdsWithin] with y hy hc hne
    let z := flatCoordinate ρ (X i) y
    have he : ‖z‖=s y := flatCoordinate_norm (rho_pos hN) hc
    have hz : z ≠ 0 := flatCoordinate_ne_zero (rho_pos hN) hc hne
    have hR := (clippedPlanarCell_mem.mp (flatCoordinate_cell X i (rho_pos hN) clip_pos.le hc hy)).1
    rw [placedTrial_on_cell hN hx hs hy]
    simpa only [cellTrial,if_pos hc,←he,Real.norm_eq_abs] using hB (flatDirection_unit hz) (norm_pos_iff.mpr hz) hR
  have hq := ((h₀.pow 2).const_mul π).div_const 2
  have ht := ((hV.add_const coreShift).add hq).add (site_log_shift (X i) (rho_pos hN))
  apply (show Tendsto _ l (𝓝 (coreShift-log ρ)) from by simpa [sub_eq_add_neg] using ht).congr
  intro y
  simp only [singularRadial]
  ring

end SphericalLogEnergy

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphericalDirectionalAction
import SphericalSectorCalibration
import SectorActionIntegrability

noncomputable section
open Set Real Filter MeasureTheory Finset
open scoped Topology Classical
namespace SphericalLogEnergy
open Sector

private theorem clip_pos : 0<clipRadius := by unfold clipRadius radiusSq; positivity

private theorem facet_direction_integrable {F : ℂ → ℝ} (hi : IntegrableOn (fun θ => F (meridianUnit θ)) (Ioo (-π) π))
    {a : ℂ} (ha : a≠0) (l u : ℝ) : IntervalIntegrable (fun θ => F (facetUnit a θ)) volume l u := by
  let f := fun θ => F (meridianUnit θ)
  have hp : Function.Periodic f (2*π) := fun θ => by simp only [f,meridianUnit,cos_add_two_pi,sin_add_two_pi]
  have hπ : -π≤π := by linarith [pi_pos]
  have hi' : IntervalIntegrable f volume (-π) (-π+2*π) := by
    rw [show -π+2*π=π by ring]
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hπ).mpr hi
  have hh := (hp.intervalIntegrable (by positivity) hi' (a.arg+l) (a.arg+u)).comp_add_left a.arg
  simpa only [f,add_sub_cancel_left,←facetUnit_angle ha] using hh

private theorem straightActionDensity_integrable {S : Finset ℂ} (hn : ∀ a∈S,a≠0) {a : ℂ} (ha : a∈S)
    (hne : (facetParameters (↑S) clipRadius a).Nonempty) :
    let l := facetLower (↑S) clipRadius a
    let u := facetUpper (↑S) clipRadius a
    IntervalIntegrable (straightActionDensity (‖a‖/2) (facetMid (↑S) clipRadius a) (facetWidth (↑S) clipRadius a)) volume l u := by
  let d := ‖a‖/2
  let l := facetLower (↑S) clipRadius a
  let u := facetUpper (↑S) clipRadius a
  let L := sectorLength d
  let C (θ : ℝ) := π*(L θ)^4/8-(L θ)^2/2+log (L θ)/(2*π)-edgeTrace (L θ)*((L θ)^2-1/π)
  have hlu : l≤u := Real.arctan_strictMono.monotone (mul_le_mul_of_nonneg_left
    (csInf_le_csSup hne (facetParameters_compact ..).bddBelow (facetParameters_compact ..).bddAbove) (by norm_num))
  have hC : ContinuousOn C (Icc l u) := by
    intro θ ht
    obtain ⟨hu,he,_⟩ := facet_angular_interval hn clip_pos ha hne ht
    have hb := (clippedPlanarCell_mem.mp (cellExit_mem S hn clip_pos hu.1)).1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (cellExit_pos S clip_pos _),hu.1,mul_one,he] at hb
    have hp : 0<L θ := (cellExit_pos S clip_pos _).trans_eq he
    have hc := (cos_pos_of_mem_Ioo ⟨(neg_pi_div_two_lt_arctan _).trans_le ht.1,ht.2.trans_lt (arctan_lt_pi_div_two _)⟩).ne'
    have hL : ContinuousAt L θ := by unfold L sectorLength; fun_prop (disch := exact hc)
    have hE := (edgeTrace_smoothAt hp (hb.trans_lt clip_below_spacing)).continuousAt.comp hL
    apply ContinuousAt.continuousWithinAt
    have hpoly := ((continuousAt_const (y := π)).mul (hL.pow 4)).div_const 8 |>.sub ((hL.pow 2).div_const 2)
    exact (hpoly.add ((hL.log hp.ne').div_const (2*π))).sub (hE.mul ((hL.pow 2).sub_const _))
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hlu).mpr
  exact ((hC.integrableOn_compact isCompact_Icc).mono Ioo_subset_Icc_self le_rfl).sub ((sectorDirichlet_integrableOn hn ha hne).div_const _)

/-- The calibrated sum in a real clipped Voronoi cell is bounded above by
its spherical mass and annular Dirichlet integrals plus explicit cutoff and
metric errors, uniformly over all facet shapes. -/
theorem cell_sector_action_lower {N : ℕ} (hN : 0<N) {X : Configuration N}
    (hs : Separated X (2/sqrt N)) (i : Fin N) {δ M : ℝ} (hδ : δ∈Ioc 0 physicalInradius)
    (hM : ∀ φ, |angularField (siteSet X i (densityScale N)) φ δ-singularRadial δ-coreShift|≤M*δ)
    (hi : IntegrableOn (fun θ => directionalAction (siteSet X i (densityScale N)) (densityScale N) δ (meridianUnit θ)) (Ioo (-π) π)) :
    let S := siteSet X i (densityScale N)
    cellSectorAction S≤(∫ θ in Ioo (-π) π, directionalAction S (densityScale N) δ (meridianUnit θ))
      +2*π*(innerError coreShift M δ+innerMassCost δ+rayMetricCost N) := by
  let S := siteSet X i (densityScale N)
  let C := innerError coreShift M δ+innerMassCost δ+rayMetricCost N
  let F (u : ℂ) := directionalAction S (densityScale N) δ u+C
  let q := (diskAction-circularLoss)/(2*π)
  let U := circleDirections S clipRadius
  have hn : ∀ a∈S,a≠0 := fun _ h => siteSet_nonzero hN hs i h
  have hπ : -π≤π := by linarith [pi_pos]
  have hF : IntegrableOn (fun θ => F (meridianUnit θ)) (Ioo (-π) π) := hi.add (integrableOn_const measure_Ioo_lt_top.ne)
  have hmer : Continuous meridianUnit := continuous_iff_continuousAt.mpr (fun θ => (meridianUnit_hasDerivAt θ).continuousAt)
  have hmeas : MeasurableSet (meridianUnit ⁻¹' U) := hmer.measurable (circleDirections_compact S clip_pos).isClosed.measurableSet
  have hcircle : circularAngle S*(diskAction-circularLoss)/(2*π) ≤ ∫ θ in (-π)..π, U.indicator F (meridianUnit θ) := by
    rw [show circularAngle S*(diskAction-circularLoss)/(2*π)=circularAngle S*q by dsimp [q]; ring,circularAngle,←intervalIntegral.integral_mul_const]
    rw [intervalIntegral.integral_of_le hπ,intervalIntegral.integral_of_le hπ,integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    have h₁ := ((integrableOn_const (C := (1:ℝ)) measure_Ioo_lt_top.ne : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioo (-π) π)).indicator hmeas).mul_const q
    apply integral_mono_ae h₁ (hF.indicator hmeas)
    filter_upwards [ae_unique_physical_sector S hn clip_pos] with θ hu
    change U.indicator (fun _ => (1:ℝ)) (meridianUnit θ)*q≤U.indicator F (meridianUnit θ)
    by_cases hc : meridianUnit θ∈U
    · simp only [indicator_of_mem hc,one_mul]
      have h := circular_directional_lower hn hN hc hu hδ (hM θ)
      dsimp only [F,C,q]
      linarith only [h]
    · simp [indicator_of_notMem hc]
  have hstraight (a : S) : straightAction (‖(a:ℂ)‖/2) (facetMid (↑S) clipRadius a) (facetWidth (↑S) clipRadius a) ≤
      ∫ θ in (-π)..π, (facetDirections S clipRadius a).indicator F (meridianUnit θ) := by
    by_cases hne : (facetParameters (↑S) clipRadius a).Nonempty
    · let l := facetLower (↑S) clipRadius a
      let u := facetUpper (↑S) clipRadius a
      let m := facetMid (↑S) clipRadius a
      let w := facetWidth (↑S) clipRadius a
      have hlu : l≤u := Real.arctan_strictMono.monotone (mul_le_mul_of_nonneg_left
        (csInf_le_csSup hne (facetParameters_compact ..).bddBelow (facetParameters_compact ..).bddAbove) (by norm_num))
      change (∫ t in (m-w)..(m+w), straightActionDensity (‖(a:ℂ)‖/2) m w t)≤_
      rw [facet_angular_integral hn clip_pos a.property hne,show m-w=l by dsimp [m,w,l,facetMid,facetWidth]; ring,
        show m+w=u by dsimp [m,w,u,facetMid,facetWidth]; ring]
      apply intervalIntegral.integral_mono_on_of_le_Ioo hlu (straightActionDensity_integrable hn a.property hne)
        (facet_direction_integrable hF (hn a a.property) l u)
      intro θ hθ
      have h := straight_directional_lower hN hs i a.property hne hθ hδ hM
      dsimp only [F,C,m,w] 
      dsimp only at h
      linarith only [h]
    · have he := facetDirections_eq_empty_of_no_parameters hn a.property hne
      have ht := Set.not_nonempty_iff_eq_empty.mp hne
      simp [he,straightAction,facetWidth,facetLower,facetMid,facetUpper,ht]
  have hp := integral_over_cell_sectors hn F hF
  rw [Fintype.sum_option] at hp
  have hsum := add_le_add hcircle (Finset.sum_le_sum (s := Finset.univ) (fun a _ => hstraight a))
  change cellSectorAction S≤_
  rw [cellSectorAction,←Finset.sum_coe_sort S]
  apply hsum.trans (le_of_eq ?_)
  apply hp.symm.trans
  change (∫ θ in Ioo (-π) π, directionalAction S (densityScale N) δ (meridianUnit θ)+C)=_
  rw [integral_add hi (integrableOn_const measure_Ioo_lt_top.ne)]
  congr 1
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hπ,intervalIntegral.integral_const]
  simp; ring

end SphericalLogEnergy

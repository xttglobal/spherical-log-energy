/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ClippedAngularIntegral
import SphericalFlatArea

noncomputable section
open Set Real Finset MeasureTheory Filter
open scoped Topology Classical
namespace SphericalLogEnergy
open Sector

private theorem clip_pos : 0<clipRadius := by unfold clipRadius radiusSq; positivity

theorem integral_over_cell_sectors {S : Finset ℂ} (hn : ∀ a∈S, a≠0) (F : ℂ → ℝ)
    (hi : IntegrableOn (fun θ => F (meridianUnit θ)) (Ioo (-π) π)) :
    (∫ θ in Ioo (-π) π, F (meridianUnit θ)) =
      ∑ k : Option (↑S:Type), ∫ θ in (-π)..π, (sectorDirections S clipRadius k).indicator F (meridianUnit θ) := by
  let A := Ioo (-π) π
  let G (k : Option (↑S:Type)) (θ : ℝ) := (sectorDirections S clipRadius k).indicator F (meridianUnit θ)
  have hmer : Continuous meridianUnit := continuous_iff_continuousAt.mpr fun θ => (meridianUnit_hasDerivAt θ).continuousAt
  have hI (k : Option (↑S:Type)) : IntegrableOn (G k) A := by
    have hset : MeasurableSet (sectorDirections S clipRadius k) := by
      cases k with
      | none => exact (circleDirections_compact S clip_pos).isClosed.measurableSet
      | some a => exact (facetDirections_compact S clip_pos a).isClosed.measurableSet
    exact hi.indicator (hmer.measurable hset)
  have he : (fun θ => F (meridianUnit θ)) =ᵐ[volume.restrict A] (fun θ => ∑ k, G k θ) := by
    filter_upwards [ae_unique_physical_sector S hn clip_pos] with θ h
    obtain ⟨k,hk,hu⟩ := h
    rw [Finset.sum_eq_single k]
    · exact (indicator_of_mem hk F).symm
    · intro b _ hbk
      exact indicator_of_notMem (fun hb => hbk (hu b hb)) F
    · simp
  rw [integral_congr_ae he,integral_finsetSum _ (fun k _ => hI k)]
  apply Finset.sum_congr rfl
  intro k _
  rw [intervalIntegral.integral_of_le (by linarith [pi_pos] : -π≤π),integral_Ioc_eq_integral_Ioo]

theorem straight_sector_area {S : Finset ℂ} (hn : ∀ a∈S, a≠0) {a : ℂ} (ha : a∈S)
    (hne : (facetParameters (↑S) clipRadius a).Nonempty) :
    (∫ θ in (-π)..π, (facetDirections S clipRadius a).indicator
      (fun u => (cellExit S clipRadius u)^2/2) (meridianUnit θ)) =
      flatArea (‖a‖/2) (facetMid (↑S) clipRadius a) (facetWidth (↑S) clipRadius a) := by
  let l := facetLower (↑S) clipRadius a
  let u := facetUpper (↑S) clipRadius a
  let d := ‖a‖/2
  have hlu : l≤u := Real.arctan_strictMono.monotone (mul_le_mul_of_nonneg_left
    (csInf_le_csSup hne (facetParameters_compact ..).bddBelow (facetParameters_compact ..).bddAbove) (by norm_num))
  have hc (θ : ℝ) (h : θ ∈ uIcc l u) : cos θ≠0 := by
    rw [uIcc_of_le hlu] at h
    exact (cos_pos_of_mem_Ioo ⟨(neg_pi_div_two_lt_arctan _).trans_le h.1,h.2.trans_lt (arctan_lt_pi_div_two _)⟩).ne'
  have hh (θ : ℝ) (h : θ ∈ uIcc l u) : HasDerivAt (fun x => d^2*tan x/2) ((sectorLength d θ)^2/2) θ := by
    apply (((hasDerivAt_tan (hc θ h)).const_mul (d^2)).div_const 2).congr_deriv
    unfold sectorLength; ring
  have hi : IntervalIntegrable (fun θ => (sectorLength d θ)^2/2) volume l u :=
    ContinuousOn.intervalIntegrable (by intro θ h; unfold sectorLength; fun_prop (disch := exact hc θ h))
  rw [facet_angular_integral hn clip_pos ha hne]
  change (∫ θ in l..u, (cellExit S clipRadius (facetUnit a θ))^2/2)=_
  calc
    _ = ∫ θ in l..u, (sectorLength d θ)^2/2 := by
      apply intervalIntegral.integral_congr
      intro θ h
      rw [uIcc_of_le hlu] at h
      dsimp only
      rw [(facet_angular_interval hn clip_pos ha hne h).2.1]
    _ = _ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hh hi]
      dsimp only [facetWidth,facetMid,flatArea,d,l,u]
      ring_nf


/-- An empty face contributes zero to both angular moments. A width-zero
face also contributes zero through its degenerate angular interval. -/
theorem facetDirections_eq_empty_of_no_parameters {S : Finset ℂ} (hn : ∀ a∈S, a≠0) {a : ℂ} (ha : a∈S)
    (hne : ¬(facetParameters (↑S) clipRadius a).Nonempty) : facetDirections S clipRadius a=∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro u hu
  let z := cellExit S clipRadius u • u
  have hz : z∈facetPoints (↑S) clipRadius a := ⟨cellExit_mem S hn clip_pos hu.1,hu.2⟩
  exact hne ⟨facetParameter a z,(facetParameter_mem_iff (hn a ha) _).mpr (by rw [facetPoint_parameter (hn a ha) hz.2]; exact hz)⟩

def circularAngle (S : Finset ℂ) := ∫ θ in (-π)..π,
  (circleDirections S clipRadius).indicator (fun _ => (1:ℝ)) (meridianUnit θ)

theorem cell_angle_partition {S : Finset ℂ} (hn : ∀ a∈S, a≠0) :
    circularAngle S + ∑ a∈S, 2*facetWidth (↑S) clipRadius a = 2*π := by
  have h := integral_over_cell_sectors hn (fun _ => (1:ℝ)) (integrableOn_const measure_Ioo_lt_top.ne)
  rw [Fintype.sum_option] at h
  have hc : (∫ θ : ℝ in Ioo (-π) π, (1:ℝ))=2*π := by
    rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by linarith [pi_pos] : -π≤π),intervalIntegral.integral_const]
    simp; ring
  rw [←hc,h]
  congr 1
  rw [←Finset.sum_coe_sort S]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hne : (facetParameters (↑S) clipRadius a).Nonempty
  · exact (straight_sector_angle hn clip_pos a.property hne).symm
  · have he := facetDirections_eq_empty_of_no_parameters hn a.property hne
    have ht := Set.not_nonempty_iff_eq_empty.mp hne
    simp [sectorDirections,he,facetWidth,facetUpper,facetLower,ht]

theorem cell_flat_area_partition {S : Finset ℂ} (hn : ∀ a∈S, a≠0) :
    flatCellArea S = circularAngle S*(clipRadius^2/2) +
      ∑ a∈S, flatArea (‖a‖/2) (facetMid (↑S) clipRadius a) (facetWidth (↑S) clipRadius a) := by
  let F := fun u => (cellExit S clipRadius u)^2/2
  have hI : IntegrableOn (fun θ => F (meridianUnit θ)) (Ioo (-π) π) :=
    (((angularExit_continuous S).pow 2).div_const 2).continuousOn.integrableOn_compact isCompact_Icc |>.mono Ioo_subset_Icc_self le_rfl
  have h := integral_over_cell_sectors hn F hI
  rw [Fintype.sum_option] at h
  change (∫ θ in Ioo (-π) π, F (meridianUnit θ))=_
  rw [h,←Finset.sum_coe_sort S]
  congr 1
  · rw [circularAngle,←intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro θ _
    by_cases hu : meridianUnit θ∈circleDirections S clipRadius
    · simp [sectorDirections,hu,F,hu.2]
    · simp [sectorDirections,hu]
  · apply Finset.sum_congr rfl
    intro a _
    by_cases hne : (facetParameters (↑S) clipRadius a).Nonempty
    · exact straight_sector_area hn a.property hne
    · have he := facetDirections_eq_empty_of_no_parameters hn a.property hne
      have ht := Set.not_nonempty_iff_eq_empty.mp hne
      simp [sectorDirections,he,flatArea,facetWidth,facetMid,facetLower,facetUpper,ht]

end SphericalLogEnergy

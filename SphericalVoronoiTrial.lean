/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphericalCellCoordinates
import ClippedTrialRays
import SphericalLipschitzTrial

noncomputable section
open Real Set Finset
open scoped InnerProductSpace Classical
namespace SphericalLogEnergy
open Sector

def siteSet {N : ℕ} (X : Configuration N) (i : Fin N) (ρ : ℝ) := (effectiveSites_finite X i ρ).toFinset

def cellTrial {N : ℕ} (X : Configuration N) (i : Fin N) (y : Point) :=
  let ρ := densityScale N
  let z := flatCoordinate ρ (X i) y
  if y ∈ sphericalClip (X i) ρ clipRadius then
    clippedTrialRay (siteSet X i ρ) clipRadius (flatDirection z) ‖z‖
  else 0

def nearestIndex {N : ℕ} (hN : 0<N) (X : Configuration N) (y : Point) :=
  Classical.choose (voronoi_covers hN X y)

def placedTrial {N : ℕ} (hN : 0<N) (X : Configuration N) (y : Point) :=
  cellTrial X (nearestIndex hN X y) y

def placedCorrection {N : ℕ} (hN : 0<N) (X : Configuration N) (y : Point) :=
  if h : ∃ i, y = X i then
    Sector.coreShift - log (densityScale N) - regularPotential X (Classical.choose h) y
  else placedTrial hN X y - configurationPotential X y

private theorem clip_pos : 0 < clipRadius := by unfold clipRadius radiusSq; positivity

private theorem siteScale_pos {N : ℕ} (hN : 0<N) : 0<densityScale N := by unfold densityScale; positivity

private theorem siteSet_nonzero {N : ℕ} (hN : 0<N) {X : Configuration N} (hs : Separated X (2/sqrt N)) (i : Fin N) :
    ∀ a ∈ siteSet X i (densityScale N), a ≠ 0 := by
  intro a ha hn
  have h := effectiveSites_separated_from_origin hN hs i a ((effectiveSites_finite ..).mem_toFinset.mp ha)
  rw [hn,norm_zero] at h
  exact (not_le.mpr (by positivity)) h

private theorem hits_boundary_of_facet {S : Finset ℂ} (hn : ∀ a ∈ S, a ≠ 0) {R : ℝ} (hR : 0<R) {z a : ℂ} (hz : z ≠ 0)
    (hcell : z ∈ clippedPlanarCell (↑S) R) (ha : a ∈ S) (hfacet : 2*⟪z,a⟫_ℝ = ‖a‖^2) :
    clippedTrialRay S R (flatDirection z) ‖z‖ = edgeTrace ‖z‖ := by
  let u := flatDirection z
  have hu := flatDirection_unit hz
  have hrad := (clipped_cell_on_ray S hn hR hu (norm_nonneg z)).mp ((flatDirection_recovers z).symm ▸ hcell)
  have hb := bisector_weight_le ha R u
  have hfix : ‖z‖*bisectorWeight a u = 1 := by
    have hf := hfacet
    nth_rw 1 [← flatDirection_recovers z] at hf
    rw [real_inner_smul_left] at hf
    rw [bisectorWeight,← mul_div_assoc,div_eq_one_iff_eq (pow_ne_zero _ (norm_ne_zero_iff.mpr (hn a ha)))]
    linarith
  have he : cellExit S R u = ‖z‖ := by
    refine le_antisymm ?_ hrad
    rw [cellExit,←one_div,div_le_iff₀ (radialGauge_pos S hR u),← hfix]
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
  have hez : cellExit S R u • u = z := he ▸ flatDirection_recovers z
  have ht : a ∈ activeFacets S R u := mem_filter.mpr ⟨ha,by simpa [hez] using hfacet⟩
  rw [clippedTrialRay_on_facet hn hR hu ht,hez]
  exact facetTrial_on_boundary (hn a ha) ⟨hcell,hfacet⟩ (norm_ne_zero_iff.mpr hz)

private theorem site_is_unique {N : ℕ} {X : Configuration N} (hx : Function.Injective X) {i j : Fin N}
    (he : X i ∈ voronoiCell X j) : i = j := by
  have h := he i
  rw [dist_self] at h
  exact hx (dist_le_zero.mp h)

theorem placed_cells_agree {N : ℕ} (hN : 0<N) {X : Configuration N} (hx : Function.Injective X) (hs : Separated X (2/sqrt N))
    {i j : Fin N} {y : Point} (hi : y ∈ voronoiCell X i) (hj : y ∈ voronoiCell X j) :
    cellTrial X i y = cellTrial X j y := by
  by_cases he : i = j
  · rw [he]
  have hd := le_antisymm (hi j) (hj i)
  have hc : y ∈ sphericalClip (X i) (densityScale N) clipRadius ↔ y ∈ sphericalClip (X j) (densityScale N) clipRadius := by
    simp only [sphericalClip,mem_setOf_eq,siteCosine,hd]
  by_cases hci : y ∈ sphericalClip (X i) (densityScale N) clipRadius
  · have hcj := hc.mp hci
    have edge {a b : Fin N} (hab : a ≠ b) (hca : y ∈ sphericalClip (X a) (densityScale N) clipRadius)
        (ha : y ∈ voronoiCell X a) (hb : y ∈ voronoiCell X b) :
        cellTrial X a y = edgeTrace (siteRadius (densityScale N) (X a) y) := by
      have hne : y ≠ X a := by rintro rfl; exact hab (site_is_unique hx hb)
      let z := flatCoordinate (densityScale N) (X a) y
      have hz := flatCoordinate_ne_zero (siteScale_pos hN) hca hne
      obtain ⟨v,hvS,hv⟩ := common_cell_active_facet X hab (siteScale_pos hN) hca ha hb
      have hcell := flatCoordinate_cell X a (siteScale_pos hN) clip_pos.le hca ha
      have hh := hits_boundary_of_facet (siteSet_nonzero hN hs a) clip_pos hz (by simpa [siteSet] using hcell)
        ((effectiveSites_finite ..).mem_toFinset.mpr hvS) hv
      simpa only [cellTrial,if_pos hca,flatCoordinate_norm (siteScale_pos hN) hca] using hh
    rw [edge he hci hi hj,edge (Ne.symm he) hcj hj hi,siteRadius_agrees X hi hj]
  · simp only [cellTrial,if_neg hci,if_neg (fun h => hci (hc.mpr h))]

theorem placedTrial_on_cell {N : ℕ} (hN : 0<N) {X : Configuration N} (hx : Function.Injective X) (hs : Separated X (2/sqrt N))
    {i : Fin N} {y : Point} (hi : y ∈ voronoiCell X i) : placedTrial hN X y = cellTrial X i y :=
  placed_cells_agree hN hx hs (Classical.choose_spec (voronoi_covers hN X y)) hi

theorem placedTrial_off_poles {N : ℕ} (hN : 0<N) (X : Configuration N) {y : Point} (hy : ∀ i, y ≠ X i) :
    trialPotential X (placedCorrection hN X) y = placedTrial hN X y := by
  rw [trialPotential,placedCorrection,dif_neg (by simpa using hy)]
  ring

theorem placed_pole_value {N : ℕ} (hN : 0<N) {X : Configuration N} (hx : Function.Injective X) (i : Fin N) :
    trialPoleValue X (placedCorrection hN X) i = coreShift - log (densityScale N) := by
  have h : ∃ j, X i = X j := ⟨i,rfl⟩
  have he := hx (Classical.choose_spec h)
  rw [trialPoleValue,placedCorrection,dif_pos h,← he]
  ring

end SphericalLogEnergy

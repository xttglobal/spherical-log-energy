/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphericalVoronoiTrial
import SphericalCellArea

noncomputable section
open Real Set Finset MeasureTheory Filter
open scoped InnerProductSpace Topology Classical
namespace SphericalLogEnergy
open Sector

private theorem clip_pos : 0<clipRadius := by unfold clipRadius radiusSq; positivity

private theorem siteScale_pos {N : ℕ} (hN : 0<N) : 0<densityScale N := by unfold densityScale; positivity

private theorem sites_nonzero {N : ℕ} (hN : 0<N) {X : Configuration N} (hs : Separated X (2/sqrt N)) (i : Fin N) :
    ∀ a ∈ siteSet X i (densityScale N), a ≠ 0 := by
  intro a ha hn
  have h := effectiveSites_separated_from_origin hN hs i a ((effectiveSites_finite ..).mem_toFinset.mp ha)
  rw [hn,norm_zero] at h
  exact (not_le.mpr (by positivity)) h

/-- The physical zero exterior matches every portion of the clipping circle,
including circle–facet–cell junctions. -/
theorem clippedTrialRay_on_perimeter {S : Finset ℂ} (hn : ∀ a ∈ S, a ≠ 0) {u : ℂ} (hu : ‖u‖=1)
    (he : cellExit S clipRadius u = clipRadius) :
    clippedTrialRay S clipRadius u clipRadius = 0 := by
  by_cases h : (activeFacets S clipRadius u).Nonempty
  · obtain ⟨a,ha⟩ := h
    let z := cellExit S clipRadius u • u
    have hnz : ‖z‖ = clipRadius := by simp [z,he,norm_smul,hu,abs_of_nonneg clip_pos.le]
    have hz : z ∈ facetPoints (↑S) clipRadius a := ⟨cellExit_mem S hn clip_pos hu,(mem_filter.mp ha).2⟩
    have hval := facetTrial_on_boundary (hn a (mem_filter.mp ha).1) hz (hnz.trans_ne clip_pos.ne')
    rw [hnz,edgeTrace_clip] at hval
    exact (clippedTrialRay_on_facet hn clip_pos hu ha _).trans hval
  · rw [clippedTrialRay_on_open_circle h,vertexTrace_clip]

theorem placedTrial_on_perimeter {N : ℕ} (hN : 0<N) {X : Configuration N} (hx : Function.Injective X)
    (hs : Separated X (2/sqrt N)) {i : Fin N} {y : Point} (hi : y ∈ voronoiCell X i)
    (hc : y ∈ sphericalClip (X i) (densityScale N) clipRadius)
    (hr : siteRadius (densityScale N) (X i) y = clipRadius) :
    placedTrial hN X y = 0 := by
  let S := siteSet X i (densityScale N)
  let z := flatCoordinate (densityScale N) (X i) y
  have he : ‖z‖ = clipRadius := (flatCoordinate_norm (siteScale_pos hN) hc).trans hr
  have hz : z ≠ 0 := norm_ne_zero_iff.mp (he.trans_ne clip_pos.ne')
  have hu := flatDirection_unit hz
  let u := flatDirection z
  have hmem : ‖z‖ • u ∈ clippedPlanarCell (↑S) clipRadius := by
    rw [flatDirection_recovers]
    simpa [S,siteSet] using flatCoordinate_cell X i (siteScale_pos hN) clip_pos.le hc hi
  have hn := sites_nonzero hN hs i
  have hge := (clipped_cell_on_ray S hn clip_pos hu (norm_nonneg z)).mp hmem
  have hle := (clippedPlanarCell_mem.mp (cellExit_mem S hn clip_pos hu)).1
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (cellExit_pos S clip_pos _).le,hu,mul_one] at hle
  rw [placedTrial_on_cell hN hx hs hi]
  change (if y ∈ sphericalClip (X i) (densityScale N) clipRadius then clippedTrialRay S clipRadius u ‖z‖ else 0) = 0
  rw [if_pos hc,he]
  exact clippedTrialRay_on_perimeter hn hu (le_antisymm hle (he ▸ hge))

/-- The geodesic excision removes only the cap about the nearest site in
each Voronoi cell, so all cross-cell cut terms are already accounted for. -/
theorem geodesicExterior_on_cell {N : ℕ} (X : Configuration N) {i : Fin N} {y : Point}
    (hi : y ∈ voronoiCell X i) {ε : ℝ} (hε : ε ∈ Icc 0 π) :
    y ∈ geodesicExterior X ε ↔ 2*sin (ε/2) ≤ dist y (X i) := by
  rw [geodesicExterior_eq X hε]
  exact ⟨fun h => h i,fun h j => h.trans (hi j)⟩

theorem integral_spherical_cell_excision {N : ℕ} (p : Point) (hN : 0<N) {X : Configuration N} (hx : Function.Injective X)
    {f : Point → ℝ} {ε : ℝ} (hε : ε ∈ Icc 0 π) (hf : IntegrableOn f (geodesicExterior X ε) (sphereArea p)) :
    (∫ y in geodesicExterior X ε, f y ∂sphereArea p) =
      ∑ i, ∫ y in voronoiCell X i ∩ {y | 2*sin (ε/2) ≤ dist y (X i)}, f y ∂sphereArea p := by
  let U := geodesicExterior X ε
  have hm : MeasurableSet U := by
    rw [show U = capsExterior X (2*sin (ε/2)) from geodesicExterior_eq X hε]
    exact capsExterior_measurable ..
  have hs (i : Fin N) : voronoiCell X i ∩ U = voronoiCell X i ∩ {y | 2*sin (ε/2) ≤ dist y (X i)} := by
    ext y
    exact and_congr_right (fun hi => geodesicExterior_on_cell X hi hε)
  rw [← integral_indicator hm]
  rw [integral_spherical_cells p hN hx ((integrable_indicator_iff hm).mpr hf)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_indicator hm,Measure.restrict_restrict hm,inter_comm,hs]

end SphericalLogEnergy

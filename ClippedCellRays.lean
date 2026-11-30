/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import VoronoiCells

noncomputable section
open Set Finset Metric
open scoped InnerProductSpace
namespace SphericalLogEnergy

/-- The inverse radial distance to the bisector associated to the effective site a. -/
def bisectorWeight (a u : ℂ) := 2*⟪u,a⟫_ℝ/‖a‖^2

/-- The finite set of inverse exit radii, including the circular clipping constraint. -/
def cellWeights (S : Finset ℂ) (R : ℝ) (u : ℂ) := insert (1/R) (S.image (fun a => bisectorWeight a u))

private theorem cellWeights_nonempty (S : Finset ℂ) (R : ℝ) (u : ℂ) : (cellWeights S R u).Nonempty :=
  ⟨1/R,mem_insert_self ..⟩

def radialGauge (S : Finset ℂ) (R : ℝ) (u : ℂ) := (cellWeights S R u).max' (cellWeights_nonempty S R u)
def cellExit (S : Finset ℂ) (R : ℝ) (u : ℂ) := (radialGauge S R u)⁻¹

theorem radialGauge_pos (S : Finset ℂ) {R : ℝ} (hR : 0<R) (u : ℂ) : 0 < radialGauge S R u :=
  lt_of_lt_of_le (one_div_pos.mpr hR) (le_max' _ _ (mem_insert_self ..))

theorem clip_weight_le (S : Finset ℂ) (R : ℝ) (u : ℂ) : 1/R ≤ radialGauge S R u :=
  le_max' _ _ (mem_insert_self ..)

theorem bisector_weight_le {S : Finset ℂ} {a : ℂ} (ha : a ∈ S) (R : ℝ) (u : ℂ) :
    bisectorWeight a u ≤ radialGauge S R u :=
  le_max' (cellWeights S R u) _ (mem_insert_of_mem (mem_image_of_mem (fun b => bisectorWeight b u) ha))

theorem radialGauge_active (S : Finset ℂ) (R : ℝ) (u : ℂ) :
    radialGauge S R u = 1/R ∨ ∃ a ∈ S, bisectorWeight a u = radialGauge S R u := by
  have h := max'_mem _ (cellWeights_nonempty S R u)
  change radialGauge S R u ∈ cellWeights S R u at h
  simpa [cellWeights] using h

/-- Along every ray the true clipped Voronoi cell occupies a single interval.
The outer endpoint is the first active physical facet or the clipping circle. -/
theorem clipped_cell_on_ray (S : Finset ℂ) (hn : ∀ a ∈ S, a ≠ 0) {R : ℝ} (hR : 0<R)
    {u : ℂ} (hu : ‖u‖=1) {r : ℝ} (hr : 0≤r) :
    r • u ∈ clippedPlanarCell (↑S) R ↔ r ≤ cellExit S R u := by
  have hg := radialGauge_pos S hR u
  have hb (a : ℂ) (ha : a ∈ S) :
      2*⟪r • u,a⟫_ℝ ≤ ‖a‖^2 ↔ r*bisectorWeight a u ≤ 1 := by
    have hd : 0 < ‖a‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (hn a ha))
    rw [real_inner_smul_left,bisectorWeight,← mul_div_assoc,div_le_one hd]
    rw [mul_left_comm]
  have hc : r ≤ R ↔ r*(1/R) ≤ 1 := by rw [← mul_div_assoc,mul_one,div_le_one hR]
  rw [clippedPlanarCell_mem,cellExit,← one_div,le_div_iff₀ hg,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,hu,mul_one]
  constructor
  · rintro ⟨h₁,h₂⟩
    rcases radialGauge_active S R u with he|⟨a,ha,he⟩
    · simpa [he] using hc.mp h₁
    · simpa [←he] using (hb a ha).mp (h₂ a ha)
  · intro h
    exact ⟨hc.mpr ((mul_le_mul_of_nonneg_left (clip_weight_le S R u) hr).trans h),
      fun a ha => (hb a ha).mpr ((mul_le_mul_of_nonneg_left (bisector_weight_le ha R u) hr).trans h)⟩

theorem cellExit_pos (S : Finset ℂ) {R : ℝ} (hR : 0<R) (u : ℂ) : 0 < cellExit S R u :=
  inv_pos.mpr (radialGauge_pos S hR u)

theorem cellExit_mem (S : Finset ℂ) (hn : ∀ a ∈ S, a ≠ 0) {R : ℝ} (hR : 0<R)
    {u : ℂ} (hu : ‖u‖ = 1) :
    cellExit S R u • u ∈ clippedPlanarCell (↑S) R :=
  (clipped_cell_on_ray S hn hR hu (cellExit_pos S hR u).le).mpr le_rfl

theorem cellExit_active (S : Finset ℂ) (hn : ∀ a ∈ S, a ≠ 0) {R : ℝ} (hR : 0<R) (u : ℂ) :
    cellExit S R u = R ∨ ∃ a ∈ S, 2*⟪cellExit S R u • u,a⟫_ℝ = ‖a‖^2 := by
  rcases radialGauge_active S R u with he|⟨a,ha,he⟩
  · left; simp [cellExit,he]
  · right
    refine ⟨a,ha,?_⟩
    have hh : cellExit S R u * bisectorWeight a u = 1 := by
      rw [he,cellExit,inv_mul_cancel₀ (radialGauge_pos S hR u).ne']
    have hd := norm_ne_zero_iff.mpr (hn a ha)
    rw [bisectorWeight,← mul_div_assoc,div_eq_one_iff_eq (pow_ne_zero _ hd)] at hh
    rw [real_inner_smul_left,mul_left_comm]
    exact hh

/-- Specializes the radial decomposition to the actual sites of an arbitrary
separated spherical configuration. -/
theorem effective_cell_on_ray {N : ℕ} (hN : 0<N) {X : Configuration N} (hs : Separated X (2/Real.sqrt N))
    (i : Fin N) {R : ℝ} (hR : 0<R) {u : ℂ} (hu : ‖u‖ = 1) {r : ℝ} (hr : 0≤r) :
    let S := effectiveSites X i (densityScale N)
    r • u ∈ clippedPlanarCell S R ↔ r ≤ cellExit (effectiveSites_finite X i (densityScale N)).toFinset R u := by
  dsimp only
  let hfin := effectiveSites_finite X i (densityScale N)
  have hz : ∀ a ∈ hfin.toFinset, a ≠ 0 := by
    intro a ha hn
    have hg := effectiveSites_separated_from_origin hN hs i a (hfin.mem_toFinset.mp ha)
    rw [hn,norm_zero] at hg
    exact (not_le.mpr (by positivity)) hg
  simpa only [Set.Finite.coe_toFinset] using clipped_cell_on_ray hfin.toFinset hz hR hu hr

end SphericalLogEnergy

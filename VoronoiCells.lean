/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CellGeometry
import EnergyMinimum
import Mathlib.Analysis.Convex.Measure

noncomputable section
namespace SphericalLogEnergy
open Set Metric
open scoped InnerProductSpace

def voronoiCell {N : ℕ} (X : Configuration N) (i : Fin N) : Set Point :=
  {p | ∀ j, dist p (X i) ≤ dist p (X j)}

theorem voronoi_covers {N : ℕ} (hN : 0 < N) (X : Configuration N) (p : Point) :
    ∃ i, p ∈ voronoiCell X i := by
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_min_image (fun j : Fin N => dist p (X j))
    ⟨⟨0,hN⟩,Finset.mem_univ _⟩
  exact ⟨i,fun j => hi j (Finset.mem_univ _)⟩

def effectiveSites {N : ℕ} (X : Configuration N) (i : Fin N) (ρ : ℝ) : Set ℂ :=
  effectiveSite ρ '' {w | ∃ j, j ≠ i ∧ chartPoint (-(X i)) w = X j}

theorem effectiveSites_finite {N : ℕ} (X : Configuration N) (i : Fin N) (ρ : ℝ) :
    (effectiveSites X i ρ).Finite := by
  apply Set.Finite.image
  apply (Set.Finite.preimage (chartPoint_injective (-(X i))).injOn (Set.finite_range X)).subset
  rintro z ⟨j,_,hj⟩
  exact ⟨j,hj.symm⟩

def clippedPlanarCell (sites : Set ℂ) (R : ℝ) : Set ℂ :=
  closedBall 0 R ∩ ⋂ y : sites, {z | 2*⟪z,(y:ℂ)⟫_ℝ ≤ ‖(y:ℂ)‖^2}

theorem clippedPlanarCell_mem {z : ℂ} {S : Set ℂ} {R : ℝ} :
    z ∈ clippedPlanarCell S R ↔ ‖z‖ ≤ R ∧ ∀ y ∈ S, 2*⟪z,y⟫_ℝ ≤ ‖y‖^2 := by
  simp [clippedPlanarCell,mem_iInter,dist_zero_right,Subtype.forall]

theorem clippedPlanarCell_compact (S : Set ℂ) (R : ℝ) : IsCompact (clippedPlanarCell S R) := by
  apply (isCompact_closedBall (0:ℂ) R).inter_right
  apply isClosed_iInter
  intro y
  apply isClosed_le _ continuous_const
  fun_prop

theorem clippedPlanarCell_convex (S : Set ℂ) (R : ℝ) : Convex ℝ (clippedPlanarCell S R) := by
  apply (convex_closedBall (0:ℂ) R).inter
  apply convex_iInter
  intro y
  intro x hx z hz a b ha hb hab
  change 2*⟪a • x + b • z,(y:ℂ)⟫_ℝ ≤ ‖(y:ℂ)‖^2
  change 2*⟪x,(y:ℂ)⟫_ℝ ≤ ‖(y:ℂ)‖^2 at hx
  change 2*⟪z,(y:ℂ)⟫_ℝ ≤ ‖(y:ℂ)‖^2 at hz
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  nlinarith only [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hz hb,
    congrArg (fun t : ℝ => t*‖(y:ℂ)‖^2) hab]

theorem clippedPlanarCell_null_boundary (S : Set ℂ) (R : ℝ) :
    MeasureTheory.volume (frontier (clippedPlanarCell S R)) = 0 :=
  (clippedPlanarCell_convex S R).addHaar_frontier MeasureTheory.volume

theorem clippedPlanarCell_inner_ball {S : Set ℂ} {R σ : ℝ}
    (hR : σ/2 ≤ R) (hsep : ∀ y ∈ S, σ ≤ ‖y‖) :
    closedBall 0 (σ/2) ⊆ clippedPlanarCell S R := by
  intro z hz
  have h : ‖z‖ ≤ σ/2 := by simpa [mem_closedBall] using hz
  refine clippedPlanarCell_mem.mpr ⟨h.trans hR,?_⟩
  intro y hy
  have hh : 2*‖z‖ ≤ ‖y‖ := by linarith [hsep y hy]
  nlinarith only [real_inner_le_norm z y,mul_le_mul_of_nonneg_right hh (norm_nonneg y)]

/-- The entire system of gnomonic half-plane constraints is equivalent to
nearest-site membership in the open hemisphere, including antipodal sites. -/
theorem clipped_cell_correspondence {N : ℕ} (X : Configuration N) (i : Fin N)
    {ρ : ℝ} (hρ : 0 < ρ) (R : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    gnomonic ρ z ∈ clippedPlanarCell (effectiveSites X i ρ) R ↔
      ‖gnomonic ρ z‖ ≤ R ∧ chartPoint (-(X i)) z ∈ voronoiCell X i := by
  have hzero : chartPoint (-(X i)) 0 = X i := by simp [chartPoint_zero]
  rw [clippedPlanarCell_mem]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro hs j
    by_cases hji : j = i
    · simp [hji]
    by_cases hp : X j = -(X i)
    · simpa [hp,hzero] using antipodal_bisector (-(X i)) hz.le
    obtain ⟨w,hw⟩ := exists_chartPoint (-(X i)) (X j) hp
    have hy : effectiveSite ρ w ∈ effectiveSites X i ρ := ⟨w,⟨j,hji,hw⟩,rfl⟩
    simpa [hzero,hw] using (gnomonic_bisector (-(X i)) hρ hz w).mpr (hs _ hy)
  · intro hv y hy
    obtain ⟨w,⟨j,_,he⟩,rfl⟩ := hy
    apply (gnomonic_bisector (-(X i)) hρ hz w).mp
    simpa [hzero,he] using hv j

theorem effectiveSites_separated_from_origin {N : ℕ} (hN : 0 < N) {X : Configuration N}
    (hs : Separated X (2/Real.sqrt N)) (i : Fin N) :
    ∀ y ∈ effectiveSites X i (densityScale N), 1/Real.sqrt Real.pi ≤ ‖y‖ := by
  rintro _ ⟨w,⟨j,hji,hj⟩,rfl⟩
  have hzero : chartPoint (-(X i)) 0 = X i := by simp [chartPoint_zero]
  have h := effective_separation hN (-(X i)) (z := w) (w := 0)
    (by simpa [hj,hzero] using hs j i hji)
  simpa [effectiveSite] using h

end SphericalLogEnergy

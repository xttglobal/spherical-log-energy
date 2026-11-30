/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ClippedTrialProfiles
import SphericalTrialPatchGeometry

noncomputable section
open Set Real Metric Finset
open scoped Topology NNReal InnerProductSpace Classical
namespace SphericalLogEnergy
open Sector

private theorem clip_pos : 0<clipRadius := by unfold clipRadius radiusSq; positivity
private theorem rho_pos {N : ℕ} (hN : 0<N) : 0<densityScale N := by unfold densityScale; positivity

private def directions (S : Finset ℂ) : Option (↑S : Type) → Set ℂ
  | none => circleDirections S clipRadius
  | some a => facetDirections S clipRadius a

private def profile (S : Finset ℂ) : Option (↑S : Type) → ℝ × ℂ → ℝ
  | none => circleProfile
  | some a => facetProfile a (facetMid (↑S) clipRadius a) (facetWidth (↑S) clipRadius a)

private theorem compact_dirs (S : Finset ℂ) (k : Option (↑S : Type)) : IsCompact (directions S k) := by
  cases k with
  | none => exact circleDirections_compact S clip_pos
  | some a => exact facetDirections_compact S clip_pos a

private theorem profile_Lip (S : Finset ℂ) (hn : ∀ a ∈ S, a ≠ 0) (k : Option (↑S : Type)) :
    HasLipschitzBoundOn (profile S k) (Set.Icc 0 clipRadius ×ˢ directions S k) := by
  cases k with
  | none => exact circleProfile_lipschitz S
  | some a => exact facetProfile_lipschitz S hn a.property _ _

private theorem profile_val (S : Finset ℂ) (hn : ∀ a ∈ S, a ≠ 0) (k : Option (↑S : Type)) {u : ℂ} (hu : u ∈ directions S k)
    {r : ℝ} (hr : 0<r) (hR : r≤clipRadius) : clippedTrialRay S clipRadius u r+log r = coreShift+r*profile S k (r,u) := by
  cases k with
  | none => exact circleProfile_value hn hu hr hR
  | some a => exact facetProfile_value hn a.property hu ⟨hr.le,hR⟩

private def outerCell {N : ℕ} (X : Configuration N) (i : Fin N) :=
  voronoiCell X i ∩ {y | siteCosine (X i) y ≤ 1/gnomonicFactor (densityScale N) clipRadius}

private def innerPatch {N : ℕ} (X : Configuration N) (i : Fin N) (k : Option (↑(siteSet X i (densityScale N)) : Type)) :=
  voronoiCell X i ∩ (sphericalClip (X i) (densityScale N) clipRadius ∩
    flatCoordinate (densityScale N) (X i) ⁻¹' radialCone (directions (siteSet X i (densityScale N)) k) clipRadius)

private theorem innerPatch_closed {N : ℕ} (X : Configuration N) (i : Fin N) (k) : IsClosed (innerPatch X i k) := by
  obtain ⟨K,hK⟩ := flatCoordinate_lipschitz (X i) (densityScale N) clipRadius
  exact (voronoiCell_closed ..).inter (hK.continuousOn.preimage_isClosed_of_isClosed (sphericalClip_closed ..)
    (radialCone_closed (compact_dirs _ k).isClosed _))

private theorem outerCell_closed {N : ℕ} (X : Configuration N) (i : Fin N) : IsClosed (outerCell X i) := by
  exact (voronoiCell_closed ..).inter (isClosed_le (by unfold siteCosine; fun_prop) continuous_const)

private theorem sites_nonzero {N : ℕ} (hN : 0<N) {X : Configuration N} (hs : Separated X (2/sqrt N)) (i : Fin N) :
    ∀ a ∈ siteSet X i (densityScale N), a ≠ 0 := by
  intro a ha hn
  have h := effectiveSites_separated_from_origin hN hs i a ((effectiveSites_finite ..).mem_toFinset.mp ha)
  rw [hn,norm_zero] at h
  exact (not_le.mpr (by positivity)) h

private theorem outer_lipschitz {N : ℕ} (hN : 0<N) {X : Configuration N} (hx : Function.Injective X) (hs : Separated X (2/sqrt N))
    (i : Fin N) : HasLipschitzBoundOn (placedCorrection hN X) (outerCell X i) := by
  have hne {y : Point} (hy : y ∈ outerCell X i) (j : Fin N) : y ≠ X j := by
    intro h
    have hh := hy.1 j
    rw [h,dist_self] at hh
    have he := dist_le_zero.mp hh
    have hcos := hy.2
    change siteCosine (X i) y ≤ _ at hcos
    rw [h,he] at hcos
    have hg : 1<gnomonicFactor (densityScale N) clipRadius := by
      unfold gnomonicFactor
      exact (Real.lt_sqrt (by norm_num)).mpr (by nlinarith [div_pos (sq_pos_of_pos clip_pos) (sq_pos_of_pos (rho_pos hN))])
    simpa [siteCosine,one_div,not_le.mpr (inv_lt_one_of_one_lt₀ hg)] using hcos
  have hP : HasLipschitzBoundOn (fun y => -configurationPotential X y) (outerCell X i) := by
    apply spherical_smooth_restriction (outerCell_closed X i).isCompact
      (fun v => -(∑ j, -log ‖v-(X j:Space)‖))
    intro y hy
    apply ContDiffAt.neg
    apply ContDiffAt.sum
    intro j _
    have hdn : (y:Space)-(X j:Space) ≠ 0 := sub_ne_zero.mpr (fun h => hne hy j (Subtype.ext h))
    exact (((contDiffAt_id.sub contDiffAt_const).norm ℝ hdn).log (norm_ne_zero_iff.mpr hdn)).neg
  apply hP.congr
  intro y hy
  have he := placedTrial_off_poles hN X (hne hy)
  rw [trialPotential] at he
  have hz : placedTrial hN X y = 0 := by
    by_cases h : y ∈ sphericalClip (X i) (densityScale N) clipRadius
    · exact placedTrial_on_perimeter hN hx hs hy.1 h (siteRadius_on_clip_boundary _ _ (rho_pos hN) clip_pos (le_antisymm hy.2 h))
    · rw [placedTrial_on_cell hN hx hs hy.1,cellTrial,if_neg h]
  linarith

private theorem inner_lipschitz {N : ℕ} (hN : 0<N) {X : Configuration N} (hx : Function.Injective X) (hs : Separated X (2/sqrt N))
    (i : Fin N) (k : Option (↑(siteSet X i (densityScale N)) : Type)) :
    HasLipschitzBoundOn (placedCorrection hN X) (innerPatch X i k) := by
  let A := innerPatch X i k
  let ρ := densityScale N
  let S := siteSet X i ρ
  let z := flatCoordinate ρ (X i)
  have hn := sites_nonzero hN hs i
  have hp := radial_cone_lipschitz (compact_dirs S k) clip_pos.le _ (profile_Lip S hn k)
  have hz : HasLipschitzBoundOn z A := (flatCoordinate_lipschitz (X i) ρ clipRadius).mono fun _ h => h.2.1
  have hcmp := hp.comp hz (fun _ h => h.2.2)
  have hc := (poleScaleCorrection_lipschitz (X i) ρ clipRadius).mono (show A ⊆ _ from fun _ h => h.2.1)
  have hreg := (regularPotential_lipschitz_on_cell hx i).mono (show A ⊆ _ from fun _ h => h.1)
  apply (((HasLipschitzBoundOn.const coreShift).add hcmp).add hc |>.sub hreg).congr
  intro y hy
  change placedCorrection hN X y = coreShift+‖z y‖*profile S k (‖z y‖,flatDirection (z y))+
    poleScaleCorrection ρ (X i) y - regularPotential X i y
  by_cases he : y = X i
  · subst y
    have hcoord : centeredCoord (X i) (X i)=0 := by simpa [centeredCoord,chartPoint_zero] using coordinateExtension_chartPoint (-(X i)) 0
    have hz0 : z (X i)=0 := by simp [z,flatCoordinate,hcoord,gnomonic]
    have hpole := placed_pole_value hN hx i
    rw [trialPoleValue] at hpole
    rw [hz0,norm_zero,zero_mul,add_zero,poleScaleCorrection,hcoord]
    simp [chartScale_zero,ρ] at *
    linarith
  · have hz0 : z y ≠ 0 := flatCoordinate_ne_zero (rho_pos hN) hy.2.1 he
    have hd : flatDirection (z y) ∈ directions S k := hy.2.2.2.resolve_left hz0
    have hh := profile_val S hn k hd (norm_pos_iff.mpr hz0) hy.2.2.1
    have heq := correction_formula_on_cell hN hx hs hy.1 hy.2.1 he
    rw [cellTrial,if_pos hy.2.1] at heq
    exact heq.trans (congrArg (fun v => v+poleScaleCorrection ρ (X i) y-regularPotential X i y) hh)

theorem placedCorrection_lipschitz {N : ℕ} (hN : 0<N) {X : Configuration N} (hx : Function.Injective X)
    (hs : Separated X (2/sqrt N)) : ∃ L, LipschitzWith L (placedCorrection hN X) := by
  let I := Σ i : Fin N, Option (Option (↑(siteSet X i (densityScale N)) : Type))
  let patch (i : I) : Set Point := i.2.elim (outerCell X i.1) (innerPatch X i.1)
  have hcover : ⋃ i, patch i = univ := by
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨i,hi⟩ := voronoi_covers hN X y
    by_cases hc : y ∈ sphericalClip (X i) (densityScale N) clipRadius
    · let z := flatCoordinate (densityScale N) (X i) y
      let S := siteSet X i (densityScale N)
      have hn := sites_nonzero hN hs i
      have hR := (clippedPlanarCell_mem.mp (flatCoordinate_cell X i (rho_pos hN) clip_pos.le hc hi)).1
      by_cases hz : z=0
      · exact mem_iUnion.mpr ⟨⟨i,some none⟩,hi,hc,hR,Or.inl hz⟩
      have hu := flatDirection_unit hz
      rcases cellExit_active S hn clip_pos (flatDirection z) with h|⟨a,ha,h⟩
      · exact mem_iUnion.mpr ⟨⟨i,some none⟩,hi,hc,hR,Or.inr ⟨hu,h⟩⟩
      · exact mem_iUnion.mpr ⟨⟨i,some (some ⟨a,ha⟩)⟩,hi,hc,hR,Or.inr ⟨hu,h⟩⟩
    · have hlow : siteCosine (X i) y ≤ 1/gnomonicFactor (densityScale N) clipRadius :=
        le_of_lt (lt_of_not_ge (show ¬1/gnomonicFactor (densityScale N) clipRadius ≤ siteCosine (X i) y from hc))
      exact mem_iUnion.mpr ⟨⟨i,none⟩,hi,hlow⟩
  refine spherical_finite_closed_lipschitz patch ?_ hcover ?_
  · rintro ⟨i,_|k⟩
    · exact outerCell_closed X i
    · exact innerPatch_closed X i k
  · rintro ⟨i,_|k⟩
    · exact outer_lipschitz hN hx hs i
    · exact inner_lipschitz hN hx hs i k

end SphericalLogEnergy

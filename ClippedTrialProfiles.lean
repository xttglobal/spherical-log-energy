/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ClippedConeLipschitz
import ClippedDirectionSets
import SectorAngularLipschitz
import SectorEdgeRegularity

noncomputable section
open Set Metric Real
open scoped NNReal InnerProductSpace
namespace SphericalLogEnergy.Sector

private theorem clip_pos : 0<clipRadius := by unfold clipRadius radiusSq; positivity

private theorem reduced_composition {E : Type*} [PseudoMetricSpace E] {D : Set E} {t v : E → ℝ} (w : ℝ)
    (ht : HasLipschitzBoundOn t D) (hv : HasLipschitzBoundOn v D) (hval : MapsTo t D (Set.Icc 0 1)) :
    HasLipschitzBoundOn (fun x => reducedHarmonic (t x) (v x) w) D := by
  obtain ⟨K,hK⟩ := ht
  obtain ⟨L,hL⟩ := hv
  let B := harmonicAngleBound w
  let C := (6*w/π)^2*π
  have hB : 0≤B := by dsimp [B,harmonicAngleBound]; positivity
  have hC : 0≤C := by dsimp [C]; positivity
  refine ⟨(B*K+C*L).toNNReal,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  rw [Real.dist_eq,Real.coe_toNNReal _ (by positivity)]
  apply (reducedHarmonic_lipschitz (hval hx) (hval hy) (v x) (v y) w).trans
  have h₁ := mul_le_mul_of_nonneg_left (hK.dist_le_mul _ hx _ hy) hB
  have h₂ := mul_le_mul_of_nonneg_left (hL.dist_le_mul _ hx _ hy) hC
  simp only [Real.dist_eq] at h₁ h₂
  change B*|t x-t y| + C*|v x-v y| ≤ _
  linarith

/-- The regular remainder after removing the logarithmic pole is c+rP(r,u)
on the sector of a particular facet. -/
def facetProfile (a : ℂ) (m w : ℝ) (p : ℝ × ℂ) :=
  let r := p.1
  let L := facetRayLength a p.2
  let v := facetRayPhase a m w p.2
  π*r/2 + (1/clipRadius)*reducedHarmonic (r/clipRadius) v w +
    (r/L^2)*(edgeTrace L-singularRadial L-coreShift-(L/clipRadius)*reducedHarmonic (L/clipRadius) v w)

def circleProfile (p : ℝ × ℂ) :=
  π*p.1/2+(1/clipRadius)*reducedHarmonic (p.1/clipRadius) 1 0

theorem facetProfile_lipschitz (S : Finset ℂ) (hn : ∀ a ∈ S, a ≠ 0) {a : ℂ} (ha : a ∈ S) (m w : ℝ) :
    HasLipschitzBoundOn (facetProfile a m w) (Set.Icc 0 clipRadius ×ˢ facetDirections S clipRadius a) := by
  let D := Set.Icc 0 clipRadius ×ˢ facetDirections S clipRadius a
  have hD : IsCompact D := isCompact_Icc.prod (facetDirections_compact S clip_pos a)
  let len (p : ℝ × ℂ) := facetRayLength a p.2
  let v (p : ℝ × ℂ) := facetRayPhase a m w p.2
  have hlen (p : ℝ × ℂ) (hp : p ∈ D) : len p ∈ Set.Ioc 0 clipRadius := by
    have he := facetRayLength_eq clip_pos (hn a ha) hp.2
    rw [show len p = cellExit S clipRadius p.2 from he]
    have hh := (clippedPlanarCell_mem.mp (cellExit_mem S hn clip_pos hp.2.1)).1
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (cellExit_pos S clip_pos _).le,hp.2.1,mul_one] at hh
    exact ⟨cellExit_pos S clip_pos _,hh⟩
  have hls (p : ℝ × ℂ) (hp : p ∈ D) : ContDiffAt ℝ 1 len p :=
    ((facetRayLength_smooth a (facetDirection_positive clip_pos (hn a ha) hp.2)).of_le le_top).comp p contDiffAt_snd
  have hvs : HasLipschitzBoundOn v D := .smooth hD (fun p hp =>
    ((facetRayPhase_smooth a m w (facetDirection_positive clip_pos (hn a ha) hp.2)).of_le le_top).comp p contDiffAt_snd)
  have hrc : HasLipschitzBoundOn (fun p : ℝ × ℂ => p.1/clipRadius) D := .smooth hD (fun _ _ => contDiffAt_fst.div_const _)
  have hlc : HasLipschitzBoundOn (fun p => len p/clipRadius) D := .smooth hD (fun p hp => (hls p hp).div_const _)
  have hnorm {r : ℝ} (hr : r ∈ Set.Icc 0 clipRadius) : r/clipRadius ∈ Set.Icc 0 1 :=
    ⟨div_nonneg hr.1 clip_pos.le,(div_le_one clip_pos).mpr hr.2⟩
  have hH := reduced_composition w hrc hvs fun _ hp => hnorm hp.1
  have hQ := reduced_composition w hlc hvs fun p hp => hnorm ⟨(hlen p hp).1.le,(hlen p hp).2⟩
  have hed : HasLipschitzBoundOn (fun p => edgeTrace (len p)-singularRadial (len p)-coreShift) D := by
    apply HasLipschitzBoundOn.smooth hD
    intro p hp
    have hp₀ := (hlen p hp).1
    have hσ : ContDiffAt ℝ 1 singularRadial (len p) := by unfold singularRadial; fun_prop (disch := positivity)
    exact ((((edgeTrace_smoothAt hp₀ ((hlen p hp).2.trans_lt clip_below_spacing)).of_le le_top).sub hσ).comp p (hls p hp)).sub contDiffAt_const
  have hpr : HasLipschitzBoundOn (fun p : ℝ × ℂ => π*p.1/2) D :=
    .smooth hD (fun _ _ => (contDiffAt_const.mul contDiffAt_fst).div_const _)
  have hb : HasLipschitzBoundOn (fun p : ℝ × ℂ => p.1/(len p)^2) D :=
    .smooth hD (fun p hp => contDiffAt_fst.div ((hls p hp).pow 2) (pow_ne_zero _ (hlen p hp).1.ne'))
  exact (hpr.add (HasLipschitzBoundOn.mul hD (.const _) hH)).add
    (HasLipschitzBoundOn.mul hD hb (hed.sub (HasLipschitzBoundOn.mul hD hlc hQ)))

theorem circleProfile_lipschitz (S : Finset ℂ) :
    HasLipschitzBoundOn circleProfile (Set.Icc 0 clipRadius ×ˢ circleDirections S clipRadius) := by
  let D := Set.Icc 0 clipRadius ×ˢ circleDirections S clipRadius
  have hD : IsCompact D := isCompact_Icc.prod (circleDirections_compact S clip_pos)
  have hrc : HasLipschitzBoundOn (fun p : ℝ × ℂ => p.1/clipRadius) D := .smooth hD (fun _ _ => contDiffAt_fst.div_const _)
  have hh := reduced_composition 0 hrc (HasLipschitzBoundOn.const (1:ℝ)) (fun p hp => ⟨div_nonneg hp.1.1 clip_pos.le,(div_le_one clip_pos).mpr hp.1.2⟩)
  have hpr : HasLipschitzBoundOn (fun p : ℝ × ℂ => π*p.1/2) D :=
    .smooth hD (fun _ _ => (contDiffAt_const.mul contDiffAt_fst).div_const _)
  exact hpr.add (HasLipschitzBoundOn.mul hD (.const _) hh)

/-- Both profiles reproduce the exact sector formula on their full closed set
of directions. The singular term is handled separately at r=0. -/
theorem facetProfile_value {S : Finset ℂ} (hn : ∀ a ∈ S, a ≠ 0) {a u : ℂ} (ha : a ∈ S)
    (hu : u ∈ facetDirections S clipRadius a) {r : ℝ} (hr : r ∈ Set.Icc 0 clipRadius) :
    clippedTrialRay S clipRadius u r + log r = coreShift+r*facetProfile a (facetMid (↑S) clipRadius a) (facetWidth (↑S) clipRadius a) (r,u) := by
  have ha₀ := hn a ha
  let z := cellExit S clipRadius u • u
  have hz : z ∈ facetPoints (↑S) clipRadius a := ⟨cellExit_mem S hn clip_pos hu.1,hu.2⟩
  have he : ‖z‖ = cellExit S clipRadius u := by simp [z,norm_smul,hu.1,abs_of_pos (cellExit_pos S clip_pos u)]
  have hL := (facet_geometry ha₀ hz).2.symm.trans he
  have hle : cellExit S clipRadius u ≤ clipRadius := he ▸ (clippedPlanarCell_mem.mp hz.1).1
  have hρ := cellExit_pos S clip_pos u
  have hmem : a ∈ activeFacets S clipRadius u := Finset.mem_filter.mpr ⟨ha,hu.2⟩
  rw [clippedTrialRay_on_facet hn clip_pos hu.1 hmem]
  unfold facetTrial trial trialRegular facetProfile facetRayPhase
  dsimp only [Prod.fst,Prod.snd]
  rw [facetRayLength_eq clip_pos ha₀ hu,hL,reducedHarmonic_factor hr _ _,
    reducedHarmonic_factor ⟨hρ.le,hle⟩ _ _]
  unfold singularRadial
  ring

theorem circleProfile_value {S : Finset ℂ} (hn : ∀ a ∈ S, a ≠ 0) {u : ℂ} (hu : u ∈ circleDirections S clipRadius)
    {r : ℝ} (hr : 0<r) (hR : r≤clipRadius) :
    clippedTrialRay S clipRadius u r+log r = coreShift+r*circleProfile (r,u) := by
  rw [clippedTrialRay_on_circle hn hu.1 hu.2 hr hR,← physical_rayValue hr hR,rayValue,circleProfile]
  have hh := reducedHarmonic_factor ⟨hr.le,hR⟩ (1:ℝ) 0
  rw [angular_harmonic_on_rays _ _ (Or.inl rfl : (1:ℝ)=1 ∨ (1:ℝ)= -1)] at hh
  change rayHarmonic r = _ at hh
  rw [hh,singularRadial]
  ring

end SphericalLogEnergy.Sector

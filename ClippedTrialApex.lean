/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ClippedCircleCompatibility
import SectorEdgeRegularity
import SectorApexRegularity

noncomputable section
open Real Set Metric Finset
namespace SphericalLogEnergy.Sector

private theorem clip_pos : 0<clipRadius := by unfold clipRadius radiusSq; positivity

private theorem angle_bound_all (S : Finset ℂ) (R : ℝ) (a : ℂ) :
    harmonicAngleBound (facetWidth (↑S) R a) ≤ 19 := by
  have h₁ := Real.arctan_lt_pi_div_two (2*sSup (facetParameters (↑S) R a))
  have h₂ := Real.neg_pi_div_two_lt_arctan (2*sInf (facetParameters (↑S) R a))
  have h₃ := Real.arctan_lt_pi_div_two (2*sInf (facetParameters (↑S) R a))
  have h₄ := Real.neg_pi_div_two_lt_arctan (2*sSup (facetParameters (↑S) R a))
  have h₅ : -3 ≤ 6*facetWidth (↑S) R a/π := by
    rw [le_div_iff₀ pi_pos]; unfold facetWidth facetUpper facetLower; linarith
  have h₆ : 6*facetWidth (↑S) R a/π ≤ 3 := by
    rw [div_le_iff₀ pi_pos]; unfold facetWidth facetUpper facetLower; linarith
  unfold harmonicAngleBound
  nlinarith only [mul_nonneg (sub_nonneg.mpr h₆) (sub_nonneg.mpr h₅)]

/-- Uniform estimate for every angle of the actual cell. δ is any certified
inner-ball radius, so the denominator of the boundary correction stays away
from zero even on facets cut short by the clipping disk. -/
theorem clippedTrialRay_apex (S : Finset ℂ) (hn : ∀ a ∈ S, a ≠ 0) {δ : ℝ} (hδ : 0<δ) (hδR : δ≤clipRadius)
    (hinner : Metric.closedBall (0:ℂ) δ ⊆ clippedPlanarCell (↑S) clipRadius) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {u : ℂ}, ‖u‖=1 → ∀ {r : ℝ}, 0<r → r≤clipRadius →
      |clippedTrialRay S clipRadius u r-singularRadial r-coreShift| ≤ r/clipRadius*19+(r/δ)^2*(M+19) := by
  have hC : ContinuousOn (fun s => |edgeTrace s-singularRadial s-coreShift|) (Icc δ clipRadius) := by
    intro s hs
    have hp : 0<s := hδ.trans_le hs.1
    have he := (edgeTrace_smoothAt hp (hs.2.trans_lt clip_below_spacing)).continuousAt
    exact ((he.sub (by unfold singularRadial; fun_prop (disch := positivity))).sub continuousAt_const).abs.continuousWithinAt
  obtain ⟨M,hM⟩ := (isCompact_Icc.image_of_continuousOn hC).bddAbove
  have hM₀ : 0≤M := (abs_nonneg _).trans (hM ⟨δ,⟨le_rfl,hδR⟩,rfl⟩)
  refine ⟨M,hM₀,?_⟩
  intro u hu r hr hrR
  let s := cellExit S clipRadius u
  have hs : ‖s • u‖ = s := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (cellExit_pos S clip_pos u).le,hu,mul_one]
  have he₀ : δ≤s := (clipped_cell_on_ray S hn clip_pos hu hδ.le).mp (hinner (by simp [Metric.mem_closedBall,norm_smul,hu,abs_of_pos hδ]))
  have he₁ : s≤clipRadius := hs ▸ (clippedPlanarCell_mem.mp (cellExit_mem S hn clip_pos hu)).1
  have hrat : 0 ≤ r/clipRadius := by positivity [clip_pos]
  by_cases h : (activeFacets S clipRadius u).Nonempty
  · obtain ⟨a,ha⟩ := h
    let z := s • u
    let w := facetWidth (↑S) clipRadius a
    let θ := facetAngle a z
    let m := facetMid (↑S) clipRadius a
    let v := (θ-m)/w
    have hz : z ∈ facetPoints (↑S) clipRadius a := ⟨cellExit_mem S hn clip_pos hu,(mem_filter.mp ha).2⟩
    have hL : sectorLength (‖a‖/2) θ = s := (facet_geometry (hn a (mem_filter.mp ha).1) hz).2.symm.trans hs
    have hb := angle_bound_all S clipRadius a
    have h₁ := (harmonics_apex_bound ⟨hr.le,hrR⟩ v w).trans (mul_le_mul_of_nonneg_left hb hrat)
    have h₂ : |harmonics s v w|≤19 := (harmonics_apex_bound ⟨hδ.le.trans he₀,he₁⟩ v w).trans <|
      (mul_le_of_le_one_left (by unfold harmonicAngleBound; positivity) ((div_le_one clip_pos).mpr he₁)).trans hb
    have hE : |edgeTrace s-singularRadial s-coreShift|≤M := hM ⟨s,⟨he₀,he₁⟩,rfl⟩
    have hcap : |edgeTrace s-singularRadial s-coreShift-harmonics s v w| ≤ M+19 :=
      (abs_sub _ _).trans (add_le_add hE h₂)
    have hval := clippedTrialRay_on_facet hn clip_pos hu ha r
    change clippedTrialRay S clipRadius u r = trial (‖a‖/2) m w r θ at hval
    rw [hval,trial,trialRegular,hL]
    change |singularRadial r+(coreShift+harmonics r v w+(r/s)^2*(edgeTrace s-singularRadial s-coreShift-harmonics s v w))-singularRadial r-coreShift| ≤ _
    calc
      _ = |harmonics r v w+(r/s)^2*(edgeTrace s-singularRadial s-coreShift-harmonics s v w)| := by congr 1; ring
      _ ≤ _ := (abs_add_le ..).trans (add_le_add h₁ (by
        rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul ((sq_le_sq₀ (div_nonneg hr.le (hδ.le.trans he₀)) (div_nonneg hr.le hδ.le)).mpr
          (div_le_div_of_nonneg_left hr.le hδ he₀)) hcap (abs_nonneg _) (sq_nonneg _)))
  · rw [clippedTrialRay_on_open_circle h,←physical_rayValue hr hrR,rayValue]
    have hb := harmonics_apex_bound ⟨hr.le,hrR⟩ (1:ℝ) 0
    rw [angular_harmonic_on_rays _ _ (Or.inl rfl : (1:ℝ)=1 ∨ (1:ℝ)= -1)] at hb
    change |rayHarmonic r| ≤ r/clipRadius*harmonicAngleBound 0 at hb
    rw [show harmonicAngleBound 0=1 by simp [harmonicAngleBound]] at hb
    rw [show singularRadial r+coreShift+rayHarmonic r-singularRadial r-coreShift = rayHarmonic r by ring]
    linarith [mul_nonneg (sq_nonneg (r/δ)) (by linarith : 0≤M+19)]

end SphericalLogEnergy.Sector

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ClippedTrialProfiles
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

noncomputable section
open Real Set Metric Filter MeasureTheory
open scoped Topology
namespace SphericalLogEnergy.Sector

def rayBoundary (V : ℝ → ℝ) (r : ℝ) :=
  π*r^4/8-r^2/2+log r/(2*π)-(singularRadial r+V r)*(r^2-1/π)

def flatRayDensity (V A : ℝ → ℝ) (r : ℝ) :=
  -2*(singularRadial r+V r)*r-
    ((deriv (fun t => singularRadial t+V t) r)^2+(A r/r)^2)*r/(2*π)

def regularRayDensity (V A : ℝ → ℝ) (r : ℝ) := ((deriv V r)^2+(A r/r)^2)*r

private theorem radial_hasDerivAt {r : ℝ} (hr : r ≠ 0) : HasDerivAt singularRadial (-1/r+π*r) r := by
  have h := (Real.hasDerivAt_log hr).neg.add (((hasDerivAt_id r).pow 2).const_mul π |>.div_const 2)
  apply h.congr_deriv
  dsimp
  ring

private theorem boundary_hasDerivAt {V : ℝ → ℝ} {r v : ℝ} (hr : r ≠ 0) (hv : HasDerivAt V v r) :
    HasDerivAt (rayBoundary V)
      (-2*(singularRadial r+V r)*r-(((-1/r+π*r)^2+2*(-1/r+π*r)*v)*r)/(2*π)) r := by
  have h := (((((hasDerivAt_id r).pow 4).const_mul π |>.div_const 8).sub (((hasDerivAt_id r).pow 2).div_const 2)).add
    ((Real.hasDerivAt_log hr).div_const (2*π))).sub (((radial_hasDerivAt hr).add hv).mul (((hasDerivAt_id r).pow 2).sub_const (1/π)))
  apply h.congr_deriv
  dsimp
  field_simp [hr,Real.pi_ne_zero]
  ring

/-- Integration by parts on a genuine positive radial annulus. The Lipschitz
regular part is sufficient to identify its weak radial derivative almost everywhere. -/
theorem annular_ray_action {V A : ℝ → ℝ} {ε L : ℝ} (hε : 0<ε) (hL : ε≤L)
    (hV : HasLipschitzBoundOn V (Icc ε L)) :
    (∫ r in ε..L, flatRayDensity V A r+regularRayDensity V A r/(2*π)) = rayBoundary V L-rayBoundary V ε := by
  have ha (r : ℝ) (hr : r ∈ Icc ε L) : r≠0 := (hε.trans_le hr.1).ne'
  have hB₁ : HasLipschitzBoundOn (fun r : ℝ => π*r^4/8-r^2/2+log r/(2*π)) (Icc ε L) :=
    .smooth isCompact_Icc (by intro r hr; fun_prop (disch := exact ha r hr))
  have hq : HasLipschitzBoundOn singularRadial (Icc ε L) :=
    .smooth isCompact_Icc (by intro r hr; unfold singularRadial; fun_prop (disch := exact ha r hr))
  have hpoly : HasLipschitzBoundOn (fun r : ℝ => r^2-1/π) (Icc ε L) := .smooth isCompact_Icc (by intro; fun_prop)
  obtain ⟨K,hK⟩ : HasLipschitzBoundOn (rayBoundary V) (Icc ε L) := hB₁.sub ((hq.add hV).mul isCompact_Icc hpoly)
  obtain ⟨K',hK'⟩ := hV
  rw [←uIcc_of_le hL] at hK hK'
  rw [←hK.absolutelyContinuousOnInterval.integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hK'.absolutelyContinuousOnInterval.ae_differentiableAt] with r hr hmem
  have hem := uIoc_subset_uIcc hmem
  have hv := (hr hem).hasDerivAt
  have hrn := ha r (by simpa [uIcc_of_le hL] using hem)
  have hZ := ((radial_hasDerivAt hrn).add hv).deriv
  change deriv (fun t => singularRadial t+V t) r = _ at hZ
  have hb := (boundary_hasDerivAt hrn hv).deriv
  rw [hb,flatRayDensity,regularRayDensity,hZ]
  ring

/-- The finite radial boundary constant at a logarithmic pole is V(0)/π. -/
theorem rayBoundary_at_apex {V : ℝ → ℝ} (hV : ContinuousWithinAt V (Ici 0) 0) :
    Tendsto (fun r => rayBoundary V r+log r/(2*π)) (𝓝[>] 0) (𝓝 (V 0/π)) := by
  have hh : ContinuousWithinAt (fun r : ℝ =>
      π*r^4/8-r^2/2+r*(r*log r)-(π*r^2/2+V r)*(r^2-1/π)) (Ici 0) 0 := by
    fun_prop (disch := first | exact hV | exact continuous_mul_log.continuousWithinAt)
  have ht := hh.tendsto.mono_left (nhdsWithin_mono _ (show Ioi (0:ℝ) ⊆ Ici 0 from Ioi_subset_Ici_self))
  apply (show Tendsto _ (𝓝[>] (0:ℝ)) (𝓝 (V 0/π)) from by simpa [div_eq_mul_inv] using ht).congr'
  filter_upwards with r
  unfold rayBoundary singularRadial
  field_simp [Real.pi_ne_zero]
  ring

/-- The actual straight-ray regular correction has a Lipschitz extension
at its apex, in precisely the radius used by the physical cell geometry. -/
theorem physical_straight_radial_lipschitz {S : Finset ℂ} (hn : ∀ a ∈ S, a≠0) {a u : ℂ} (ha : a ∈ S)
    (hu : u ∈ facetDirections S clipRadius a) :
    let z := cellExit S clipRadius u • u
    HasLipschitzBoundOn (fun r => trialRegular (‖a‖/2) (facetMid (↑S) clipRadius a)
      (facetWidth (↑S) clipRadius a) r (facetAngle a z)) (Icc 0 clipRadius) := by
  let m := facetMid (↑S) clipRadius a
  let w := facetWidth (↑S) clipRadius a
  let D := Icc 0 clipRadius
  have hp := (facetProfile_lipschitz S hn ha m w).comp
    (show HasLipschitzBoundOn (fun r : ℝ => (r,u)) D from HasLipschitzBoundOn.prod (f := id) ⟨1,LipschitzWith.id.lipschitzOnWith⟩ (.const u)) (fun r hr => ⟨hr,hu⟩)
  have hlin : HasLipschitzBoundOn (fun r : ℝ => r) D := ⟨1,LipschitzWith.id.lipschitzOnWith⟩
  have hp' := hlin.mul isCompact_Icc hp
  have hq : HasLipschitzBoundOn (fun r : ℝ => π*r^2/2) D := .smooth isCompact_Icc (by intro; fun_prop)
  apply (((HasLipschitzBoundOn.const coreShift).add hp').sub hq).congr
  intro r hr
  have he := facetProfile_value hn ha hu hr
  rw [clippedTrialRay_on_facet hn (by unfold clipRadius radiusSq; positivity) hu.1 (Finset.mem_filter.mpr ⟨ha,hu.2⟩)] at he
  unfold facetTrial trial singularRadial at he
  dsimp [m,w,Function.comp_def] at *
  linarith

end SphericalLogEnergy.Sector

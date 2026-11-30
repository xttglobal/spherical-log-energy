/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SectorRadialAction
import ClippedSectorIntervals

noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology
namespace SphericalLogEnergy.Sector

/-- The puncture subtraction cancels exactly on each true physical radial
ray. It uses the value of the regular part, including the theta shift. -/
theorem ray_action_limit {V A : ℝ → ℝ} {L : ℝ} (hL : 0<L)
    (hV : HasLipschitzBoundOn V (Icc 0 L)) :
    Tendsto (fun ε => (∫ r in ε..L, flatRayDensity V A r+regularRayDensity V A r/(2*π))
      +log ε⁻¹/(2*π)+V 0/π) (𝓝[>] 0) (𝓝 (rayBoundary V L)) := by
  obtain ⟨K,hK⟩ := hV
  have hv : ContinuousWithinAt V (Ici 0) 0 := by
    have hh := hK.continuousOn 0 ⟨le_rfl,hL.le⟩
    have heq : Icc 0 L =ᶠ[𝓝 (0:ℝ)] Ici 0 := by
      filter_upwards [Iio_mem_nhds hL] with r hr
      change (0≤r ∧ r≤L) = (0≤r)
      exact propext (and_iff_left (show r<L from hr).le)
    exact hh.congr_set heq
  have hh := (tendsto_const_nhds (x := rayBoundary V L)).sub (rayBoundary_at_apex hv)
  have hh' := hh.add_const (V 0/π)
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε<L := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hL)
  apply (show Tendsto _ (𝓝[>] (0:ℝ)) (𝓝 (rayBoundary V L)) from by simpa using hh').congr'
  filter_upwards [self_mem_nhdsWithin,hsmall] with ε he hl
  have hε : 0<ε := he
  rw [annular_ray_action hε hl.le (HasLipschitzBoundOn.mono ⟨K,hK⟩ (fun _ hr => ⟨hε.le.trans hr.1,hr.2⟩)),Real.log_inv]
  ring

/-- The manuscript's straight-action integrand is the evaluated outer
boundary contribution minus the regular Dirichlet energy on the ray. -/
theorem straight_ray_action_limit {S : Finset ℂ} (hn : ∀ a ∈ S, a≠0) {a u : ℂ} (ha : a ∈ S)
    (hu : u ∈ facetDirections S clipRadius a) :
    let θ := facetAngle a (cellExit S clipRadius u • u)
    let L := sectorLength (‖a‖/2) θ
    let m := facetMid (↑S) clipRadius a
    let w := facetWidth (↑S) clipRadius a
    let V := fun r => trialRegular (‖a‖/2) m w r θ
    let A := fun r => deriv (trialRegular (‖a‖/2) m w r) θ
    Tendsto (fun ε => (∫ r in ε..L, flatRayDensity V A r+regularRayDensity V A r/(2*π))
      +log ε⁻¹/(2*π)+coreShift/π-sectorDirichlet (‖a‖/2) m w θ/(2*π)) (𝓝[>] 0)
      (𝓝 (π*L^4/8-L^2/2+log L/(2*π)-edgeTrace L*(L^2-1/π)-sectorDirichlet (‖a‖/2) m w θ/(2*π))) := by
  let z := cellExit S clipRadius u • u
  let θ := facetAngle a z
  let d := ‖a‖/2
  let L := sectorLength d θ
  let m := facetMid (↑S) clipRadius a
  let w := facetWidth (↑S) clipRadius a
  let V := fun r => trialRegular d m w r θ
  let A := fun r => deriv (trialRegular d m w r) θ
  have hR : 0<clipRadius := by unfold clipRadius radiusSq; positivity
  have hz : z ∈ facetPoints (↑S) clipRadius a := ⟨cellExit_mem S hn hR hu.1,hu.2⟩
  have he : ‖z‖=cellExit S clipRadius u := by simp [z,hu.1,abs_of_pos (cellExit_pos S hR u)]
  have hlen : L=cellExit S clipRadius u := (facet_geometry (hn a ha) hz).2.symm.trans he
  have hL : 0<L := hlen ▸ cellExit_pos S hR u
  have hmax : L≤clipRadius := ((facet_geometry (hn a ha) hz).2.symm.trans_le (clippedPlanarCell_mem.mp hz.1).1)
  have hV : HasLipschitzBoundOn V (Icc 0 L) := (physical_straight_radial_lipschitz hn ha hu).mono (fun _ hr => ⟨hr.1,hr.2.trans hmax⟩)
  have hv0 : V 0=coreShift := by
    have hh := harmonics_apex_bound ⟨le_rfl,hR.le⟩ ((θ-m)/w) w
    have e : harmonics 0 ((θ-m)/w) w=0 := abs_nonpos_iff.mp (by simpa using hh)
    simp [V,trialRegular,e]
  have hZ : singularRadial L+V L=edgeTrace L := trial_on_facet (m := m) (w := w) hL.ne'
  have h := (ray_action_limit (A := A) hL hV).sub_const (sectorDirichlet d m w θ/(2*π))
  simpa only [hv0,rayBoundary,hZ] using h

end SphericalLogEnergy.Sector

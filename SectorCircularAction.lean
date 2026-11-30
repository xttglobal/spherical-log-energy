/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SectorPhysicalAction
import SphericalCircularSector

noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace SphericalLogEnergy.Sector

private theorem clip_pos : 0<clipRadius := by unfold clipRadius radiusSq; positivity

def circleRegular (r : ℝ) := coreShift+r*circleProfile (r,1)-π*r^2/2

theorem circleRegular_represents {r : ℝ} (hr : 0<r) (hle : r≤clipRadius) :
    singularRadial r+circleRegular r=vertexTrace r := by
  let S : Finset ℂ := ∅
  have hn : ∀ a ∈ S, a≠0 := by simp [S]
  have he : cellExit S clipRadius 1=clipRadius := by
    rcases cellExit_active S hn clip_pos (1:ℂ) with he|⟨a,ha,_⟩
    · exact he
    · simp [S] at ha
  have hu : (1:ℂ) ∈ circleDirections S clipRadius := ⟨norm_one,he⟩
  have h := circleProfile_value hn hu hr hle
  rw [clippedTrialRay_on_circle hn hu.1 he hr hle] at h
  unfold singularRadial circleRegular
  linarith

theorem circleRegular_lipschitz : HasLipschitzBoundOn circleRegular (Icc 0 clipRadius) := by
  let S : Finset ℂ := ∅
  have hn : ∀ a ∈ S, a≠0 := by simp [S]
  have he : cellExit S clipRadius 1=clipRadius := by
    rcases cellExit_active S hn clip_pos (1:ℂ) with he|⟨a,ha,_⟩
    · exact he
    · simp [S] at ha
  have hu : (1:ℂ) ∈ circleDirections S clipRadius := ⟨norm_one,he⟩
  have h := (circleProfile_lipschitz S).comp
    (show HasLipschitzBoundOn (fun r : ℝ => (r,(1:ℂ))) (Icc 0 clipRadius) from
      HasLipschitzBoundOn.prod (f := id) ⟨1,LipschitzWith.id.lipschitzOnWith⟩ (.const 1))
    (fun _ hr => ⟨hr,hu⟩)
  have hid : HasLipschitzBoundOn (fun r : ℝ => r) (Icc 0 clipRadius) := ⟨1,LipschitzWith.id.lipschitzOnWith⟩
  exact ((HasLipschitzBoundOn.const coreShift).add (hid.mul isCompact_Icc h)).sub
    (HasLipschitzBoundOn.smooth isCompact_Icc (fun r _ => by fun_prop))

private theorem on_circle_locally {r : ℝ} (hr : r ∈ Ioo 0 clipRadius) :
    (fun t => singularRadial t+circleRegular t) =ᶠ[𝓝 r] vertexTrace := by
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
  exact circleRegular_represents ht.1 ht.2.le

private theorem radial_deriv {r : ℝ} (hr : 0<r) : HasDerivAt singularRadial (-1/r+π*r) r := by
  have hh := (Real.hasDerivAt_log hr.ne').neg.add (((hasDerivAt_id r).pow 2).const_mul π |>.div_const 2)
  apply hh.congr_deriv
  dsimp
  ring

theorem circleRegular_energy :
    (∫ r in (0:ℝ)..clipRadius, regularRayDensity circleRegular (fun _ => 0) r)=circularLoss := by
  obtain ⟨K,hK⟩ := circleRegular_lipschitz
  rw [←uIcc_of_le clip_pos.le] at hK
  unfold circularLoss
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hK.absolutelyContinuousOnInterval.ae_differentiableAt,volume.ae_ne clipRadius] with r hd hn hr
  have hr' : r ∈ Ioc 0 clipRadius := by simpa [uIoc_of_le clip_pos.le] using hr
  have ht := (hd (uIoc_subset_uIcc hr)).hasDerivAt
  have he := ((radial_deriv hr'.1).add ht).congr_of_eventuallyEq (on_circle_locally ⟨hr'.1,lt_of_le_of_ne hr'.2 hn⟩).symm
  rw [he.deriv,regularRayDensity]
  ring

/-- The circular Voronoi sectors pay the claimed constant per unit angle, with
the actual theta vertex trace on the sphere. -/
theorem physical_circle_action_limit :
    Tendsto (fun δ => (∫ r in δ..clipRadius, -2*vertexTrace r*r-(deriv vertexTrace r)^2*r/(2*π))
      +log δ⁻¹/(2*π)+coreShift/π) (𝓝[>] 0) (𝓝 ((diskAction-circularLoss)/(2*π))) := by
  have h := flat_ray_action_limit (V := circleRegular) (A := fun _ => 0) (B := fun _ => 0)
    clip_pos circleRegular_lipschitz measurable_const (fun _ _ => rfl) (K := 0) le_rfl (by simp)
  have hv0 : circleRegular 0=coreShift := by simp [circleRegular]
  have hZ := circleRegular_represents clip_pos le_rfl
  rw [vertexTrace_clip] at hZ
  rw [hv0,rayBoundary,hZ,circleRegular_energy] at h
  have hout : π*clipRadius^4/8-clipRadius^2/2+log clipRadius/(2*π)-0*(clipRadius^2-1/π)-circularLoss/(2*π)=
      (diskAction-circularLoss)/(2*π) := by unfold diskAction; field_simp [pi_ne_zero]; ring
  rw [hout] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)),mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds clip_pos)] with δ h₀ hδ
  congr 2
  apply intervalIntegral.integral_congr_ae
  filter_upwards [volume.ae_ne clipRadius] with r hn hr
  have hh : r ∈ Ioc δ clipRadius := by simpa [uIoc_of_le (show δ<clipRadius from hδ).le] using hr
  have hri : r ∈ Ioo 0 clipRadius := ⟨(show 0<δ from h₀).trans hh.1,lt_of_le_of_ne hh.2 hn⟩
  rw [flatRayDensity,circleRegular_represents hri.1 hri.2.le,(on_circle_locally hri).deriv_eq]
  ring

end SphericalLogEnergy.Sector

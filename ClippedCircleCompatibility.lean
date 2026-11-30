/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ClippedTrialRays
import VertexCalibration

noncomputable section
open Real Set Finset
namespace SphericalLogEnergy.Sector

theorem clip_below_spacing : clipRadius < Triangular.spacing := by
  have hs : 0 < Triangular.spacing := by unfold Triangular.spacing; positivity
  by_contra! h
  have h₁ : 1 ≤ clipRadius/Triangular.spacing := (one_le_div hs).mpr h
  have h₂ : 1 ≤ (clipRadius/Triangular.spacing)^6 := one_le_pow₀ h₁
  rw [clip_spacing_ratio] at h₂
  norm_num at h₂

theorem physical_rayValue {r : ℝ} (hr : 0<r) (hR : r≤clipRadius) : rayValue r = vertexTrace r := by
  exact (vertexTrace_series hr hR).symm

/-- Along every circular part of the cell boundary the entire radial profile
is the physical triangular-lattice vertex trace, including all ties with facets. -/
theorem clippedTrialRay_on_circle {S : Finset ℂ} (hn : ∀ a ∈ S, a ≠ 0)
    {u : ℂ} (hu : ‖u‖=1) (he : cellExit S clipRadius u = clipRadius) {r : ℝ} (hr : 0<r) (hR : r≤clipRadius) :
    clippedTrialRay S clipRadius u r = vertexTrace r := by
  have hRp : 0<clipRadius := by unfold clipRadius radiusSq; positivity
  by_cases hs : (activeFacets S clipRadius u).Nonempty
  · obtain ⟨a,ha⟩ := hs
    let z := cellExit S clipRadius u • u
    have hz : z ∈ facetPoints (↑S) clipRadius a := ⟨cellExit_mem S hn hRp hu,(mem_filter.mp ha).2⟩
    have hnz : ‖z‖ = clipRadius := by simp [z,he,norm_smul,hu,abs_of_nonneg hRp.le]
    have ha' := hn a (mem_filter.mp ha).1
    have hθ := shared_circle_is_endpoint ha' hz hnz
    have hL := (facet_geometry ha' hz).2.symm.trans hnz
    rw [clippedTrialRay_on_facet hn hRp hu ha]
    change facetTrial S clipRadius a z r = _
    rw [facetTrial,trial_on_endpoint hθ,hL,physical_rayValue hr hR,physical_rayValue hRp le_rfl,vertexTrace_clip,edgeTrace_clip]
    ring
  · exact clippedTrialRay_on_open_circle hs r

end SphericalLogEnergy.Sector

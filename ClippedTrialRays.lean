/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ClippedFacetEndpoints
import SphericalTrialPlacement

noncomputable section
open Real Set Finset
open scoped InnerProductSpace
namespace SphericalLogEnergy.Sector

/-- A degenerate facet lies on a single ray. The zero angular weight gives
the same trace as either bordering ray of a positive-width sector. -/
theorem trial_on_endpoint {d m w θ : ℝ} (hθ : θ = m+w ∨ θ = m-w) (r : ℝ) :
    trial d m w r θ = rayValue r+(r/sectorLength d θ)^2*(edgeTrace (sectorLength d θ)-rayValue (sectorLength d θ)) := by
  by_cases hw : w = 0
  · subst w
    have hh (r u : ℝ) : harmonics r u 0 = rayHarmonic r := by
      unfold harmonics rayHarmonic
      apply tsum_congr
      intro k
      simp
    simp only [trial,trialRegular,hh,rayValue]
    ring
  · exact trial_on_shared_ray hw hθ r

def facetTrial (S : Finset ℂ) (R : ℝ) (a z : ℂ) (r : ℝ) :=
  trial (‖a‖/2) (facetMid (↑S) R a) (facetWidth (↑S) R a) r (facetAngle a z)

def activeFacets (S : Finset ℂ) (R : ℝ) (u : ℂ) :=
  S.filter (fun a => 2*⟪cellExit S R u • u,a⟫_ℝ = ‖a‖^2)

/-- Actual trial on the ray of the clipped planar Voronoi cell. Radius zero
is treated separately when defining the regular part at a pole. -/
def clippedTrialRay (S : Finset ℂ) (R : ℝ) (u : ℂ) (r : ℝ) :=
  if h : (activeFacets S R u).Nonempty then
    facetTrial S R (Classical.choose h) (cellExit S R u • u) r
  else vertexTrace r

private theorem touches {S : Finset ℂ} (hn : ∀ a ∈ S, a ≠ 0) {R : ℝ} (hR : 0<R) {u a : ℂ} (hu : ‖u‖ = 1)
    (ha : a ∈ activeFacets S R u) : cellExit S R u • u ∈ facetPoints (↑S) R a :=
  ⟨cellExit_mem S hn hR hu,(mem_filter.mp ha).2⟩

theorem facetTrial_on_boundary {S : Finset ℂ} {R : ℝ} {a z : ℂ} (ha : a ≠ 0) (hz : z ∈ facetPoints (↑S) R a)
    (hn : ‖z‖ ≠ 0) : facetTrial S R a z ‖z‖ = edgeTrace ‖z‖ := by
  have h := (facet_geometry ha hz).2
  unfold facetTrial
  rw [h, trial_on_facet (h.symm.trans_ne hn)]

/-- Changing the active facet at a corner preserves the entire radial profile. -/
theorem facetTrial_choice_independent {S : Finset ℂ} {R : ℝ} {a b z : ℂ} (hn : ∀ a ∈ S, a ≠ 0)
    (ha : a ∈ S) (hb : b ∈ S) (hza : z ∈ facetPoints (↑S) R a) (hzb : z ∈ facetPoints (↑S) R b) (r : ℝ) :
    facetTrial S R a z r = facetTrial S R b z r := by
  by_cases he : a = b
  · rw [he]
  have hA := shared_facet_is_endpoint (hn a ha) (hn b hb) he hb hza hzb
  have hB := shared_facet_is_endpoint (hn b hb) (hn a ha) (Ne.symm he) ha hzb hza
  unfold facetTrial
  rw [trial_on_endpoint hA,trial_on_endpoint hB,← (facet_geometry (hn a ha) hza).2,← (facet_geometry (hn b hb) hzb).2]

theorem clippedTrialRay_on_facet {S : Finset ℂ} (hn : ∀ a ∈ S, a ≠ 0) {R : ℝ} (hR : 0<R)
    {a u : ℂ} (hu : ‖u‖=1) (ha : a ∈ activeFacets S R u) (r : ℝ) :
    clippedTrialRay S R u r = facetTrial S R a (cellExit S R u • u) r := by
  have h : (activeFacets S R u).Nonempty := ⟨a,ha⟩
  have hh := Classical.choose_spec h
  rw [clippedTrialRay,dif_pos h]
  exact facetTrial_choice_independent hn (mem_filter.mp hh).1 (mem_filter.mp ha).1 (touches hn hR hu hh) (touches hn hR hu ha) r

theorem clippedTrialRay_on_open_circle {S : Finset ℂ} {R : ℝ} {u : ℂ} (h : ¬(activeFacets S R u).Nonempty) (r : ℝ) :
    clippedTrialRay S R u r = vertexTrace r := by simp [clippedTrialRay,h]

end SphericalLogEnergy.Sector

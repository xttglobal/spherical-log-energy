/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphericalPhysicalRays
import SphericalCircularSector
import ClippedSectorIntervals
import ClippedFacetAdmissibility
import SectorReflection
import PhysicalTrialGradient

noncomputable section
open Set Real Filter MeasureTheory
open scoped Topology
namespace SphericalLogEnergy
open Sector

private theorem clip_pos : 0<clipRadius := by unfold clipRadius radiusSq; positivity

theorem meridianUnit_add (s t : ℝ) : meridianUnit (s+t)=meridianUnit s*meridianUnit t := by
  apply Complex.ext <;> simp [meridianUnit,Real.cos_add,Real.sin_add,Complex.mul_re,Complex.mul_im] <;> ring

def directionField (S : Finset ℂ) (u : ℂ) := clippedTrialRay S clipRadius u
def directionDerivative (S : Finset ℂ) (u : ℂ) (r : ℝ) :=
  deriv (fun t => directionField S (u*meridianUnit t) r) 0

theorem directionDerivative_meridian (S : Finset ℂ) (θ r : ℝ) :
    directionDerivative S (meridianUnit θ) r=deriv (fun t => angularField S t r) θ := by
  unfold directionDerivative
  simp_rw [←meridianUnit_add]
  simpa only [add_zero,angularField,directionField] using deriv_comp_const_add (fun t => angularField S t r) θ 0

theorem straight_directionField {S : Finset ℂ} (hn : ∀ a∈S, a≠0) {a : ℂ} (ha : a∈S)
    (hne : (facetParameters (↑S) clipRadius a).Nonempty) {θ : ℝ}
    (hθ : θ ∈ Icc (facetLower (↑S) clipRadius a) (facetUpper (↑S) clipRadius a)) (r : ℝ) :
    directionField S (facetUnit a θ) r =
      trial (‖a‖/2) (facetMid (↑S) clipRadius a) (facetWidth (↑S) clipRadius a) r θ := by
  obtain ⟨hu,_,he⟩ := facet_angular_interval hn clip_pos ha hne hθ
  rw [directionField,clippedTrialRay_on_facet hn clip_pos hu.1 (Finset.mem_filter.mpr ⟨ha,hu.2⟩),facetTrial,he]

theorem straight_directionDerivative {S : Finset ℂ} (hn : ∀ a∈S, a≠0) {a : ℂ} (ha : a∈S)
    (hne : (facetParameters (↑S) clipRadius a).Nonempty) {θ : ℝ}
    (hθ : θ ∈ Ioo (facetLower (↑S) clipRadius a) (facetUpper (↑S) clipRadius a)) (r : ℝ) :
    directionDerivative S (facetUnit a θ) r =
      deriv (fun t => trial (‖a‖/2) (facetMid (↑S) clipRadius a) (facetWidth (↑S) clipRadius a) r t) θ := by
  have he : (fun t => directionField S (facetUnit a t) r) =ᶠ[𝓝 θ]
      (fun t => trial (‖a‖/2) (facetMid (↑S) clipRadius a) (facetWidth (↑S) clipRadius a) r t) := by
    filter_upwards [Icc_mem_nhds hθ.1 hθ.2] with t ht
    exact straight_directionField hn ha hne ht r
  have hshift := deriv_comp_const_add (fun t => angularField S t r) a.arg θ
  simp_rw [facetUnit_angle (hn a ha)] at he ⊢
  exact (directionDerivative_meridian ..).trans (hshift.symm.trans he.deriv_eq)

theorem circular_direction_derivatives {S : Finset ℂ} (hn : ∀ a∈S, a≠0) {θ : ℝ}
    (hc : meridianUnit θ∈circleDirections S clipRadius)
    (hu : ∃! k, meridianUnit θ∈sectorDirections S clipRadius k) {r : ℝ} (hr : r∈Ioo 0 clipRadius) :
    directionField S (meridianUnit θ) r=vertexTrace r ∧
    deriv (directionField S (meridianUnit θ)) r=deriv vertexTrace r ∧
    directionDerivative S (meridianUnit θ) r=0 := by
  have he : directionField S (meridianUnit θ) =ᶠ[𝓝 r] vertexTrace := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
    exact clippedTrialRay_on_circle hn hc.1 hc.2 hs.1 hs.2.le
  have hang : (fun t => angularField S t r) =ᶠ[𝓝 θ] (fun _ => vertexTrace r) := by
    filter_upwards [unique_circle_is_locally_circle hn clip_pos hc hu] with t ht
    exact clippedTrialRay_on_circle hn ht.1 ht.2 hr.1 hr.2.le
  exact ⟨he.eq_of_nhds,he.deriv_eq,(directionDerivative_meridian ..).trans (hang.deriv_eq.trans (deriv_const _ _))⟩

private theorem signed_trial_bounds {d m w r θ : ℝ} (ha : Admissible d |m| w) (hw : 0<w)
    (ht : θ ∈ Icc (m-w) (m+w)) (hr : 0<r) (hrL : r≤sectorLength d θ) (hL : sectorLength d θ<clipRadius) :
    |trial d m w r θ|≤ -log r+36 ∧ |deriv (fun s => trial d m w s θ) r|≤21/r+800*r ∧
      |deriv (fun t => trial d m w r t) θ|≤3+6300*r^2 := by
  by_cases hm : 0≤m
  · rw [abs_of_nonneg hm] at ha
    exact ⟨straight_trial_value_bound ha ht hr hrL,straight_trial_radial_bound ha hw ht hr hrL (hrL.trans_lt hL),
      straight_trial_angular_bound ha hw ht hr hrL hL⟩
  rw [abs_of_neg (not_le.mp hm)] at ha
  have ht' : -θ∈Icc (-m-w) (-m+w) := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have he (s t : ℝ) : trial d (-m) w s (-t)=trial d m w s t := by simp only [trial,trialRegular_reflect]
  have hleq : sectorLength d (-θ)=sectorLength d θ := by simp [sectorLength]
  have hA := straight_trial_value_bound ha ht' hr (hleq.symm ▸ hrL)
  have hR := straight_trial_radial_bound ha hw ht' hr (hleq.symm ▸ hrL) (hrL.trans_lt hL)
  have hT := straight_trial_angular_bound ha hw ht' hr (hleq.symm ▸ hrL) (hleq.symm ▸ hL)
  have heθ : (fun t => trial d (-m) w r t)=fun t => trial d m w r (-t) := funext (fun t => by simpa only [neg_neg] using he r (-t))
  rw [heθ,deriv_comp_neg,neg_neg,abs_neg] at hT
  simpa only [he] using And.intro hA (And.intro hR hT)

theorem straight_physical_bounds {N : ℕ} (hN : 0<N) {X : Configuration N} (hs : Separated X (2/sqrt N))
    (i : Fin N) {a : ℂ} (ha : a∈siteSet X i (densityScale N))
    (hne : (facetParameters (↑(siteSet X i (densityScale N))) clipRadius a).Nonempty) {θ r : ℝ}
    (ht : θ∈Ioo (facetLower (↑(siteSet X i (densityScale N))) clipRadius a) (facetUpper (↑(siteSet X i (densityScale N))) clipRadius a))
    (hr : 0<r) (hrL : r≤sectorLength (‖a‖/2) θ) :
    let S := siteSet X i (densityScale N)
    let u := facetUnit a θ
    |directionField S u r|≤ -log r+36 ∧ |deriv (directionField S u) r|≤21/r+800*r ∧ |directionDerivative S u r|≤3+6300*r^2 := by
  let S := siteSet X i (densityScale N)
  let m := facetMid (↑S) clipRadius a
  let w := facetWidth (↑S) clipRadius a
  let L := sectorLength (‖a‖/2) θ
  let u := facetUnit a θ
  have hn : ∀ b∈S, b≠0 := fun _ h => siteSet_nonzero hN hs i h
  have ht' : θ∈Icc (m-w) (m+w) := by dsimp [m,w,facetMid,facetWidth]; exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hw : 0<w := by dsimp [w,facetWidth]; linarith [ht.1,ht.2]
  have hco : (↑S : Set ℂ)=effectiveSites X i (densityScale N) := Set.Finite.coe_toFinset _
  have had : Admissible (‖a‖/2) |m| w := by
    unfold m w; rw [hco]; apply physical_facet_admissible hN hs i ((effectiveSites_finite ..).mem_toFinset.mp ha)
    simpa only [←hco] using hw
  have hθc := show θ∈Icc _ _ from ⟨ht.1.le,ht.2.le⟩
  obtain ⟨hu,hlen,hang⟩ := facet_angular_interval hn clip_pos ha hne hθc
  have hpoint : cellExit S clipRadius u • u ∈ facetPoints (↑S) clipRadius a := ⟨cellExit_mem S hn clip_pos hu.1,hu.2⟩
  have hnorm : ‖cellExit S clipRadius u • u‖=L := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (cellExit_pos S clip_pos _),hu.1,mul_one,hlen]
  have hR : L<clipRadius := by
    apply lt_of_le_of_ne (hnorm ▸ (clippedPlanarCell_mem.mp hpoint.1).1)
    intro h
    have hh := shared_circle_is_endpoint (hn a ha) hpoint (hnorm.trans h)
    rw [hang] at hh
    rcases hh with he|he <;> unfold facetMid facetWidth at he <;> linarith [ht.1,ht.2]
  have hf : directionField S u=fun s => trial (‖a‖/2) m w s θ := funext fun s => straight_directionField hn ha hne hθc s
  dsimp only
  rw [show siteSet X i (densityScale N)=S from rfl,show facetUnit a θ=u from rfl,hf,straight_directionDerivative hn ha hne ht]
  exact signed_trial_bounds had hw ht' hr hrL hR

end SphericalLogEnergy

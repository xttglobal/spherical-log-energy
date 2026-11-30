/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ClippedCircleCompatibility
import SphericalTrialPlacement

noncomputable section
open Set Metric Real Finset
open scoped InnerProductSpace
namespace SphericalLogEnergy

private theorem gauge_le_iff (S : Finset ℂ) (R : ℝ) (u : ℂ) (b : ℝ) :
    radialGauge S R u ≤ b ↔ 1/R≤b ∧ ∀ a ∈ S, bisectorWeight a u≤b := by
  constructor
  · exact fun h => ⟨(clip_weight_le ..).trans h,fun a ha => (bisector_weight_le ha R u).trans h⟩
  · rintro ⟨hc,hs⟩
    rcases radialGauge_active S R u with h|⟨a,ha,h⟩
    · rwa [h]
    · rw [←h]; exact hs a ha

theorem radialGauge_continuous (S : Finset ℂ) (R : ℝ) : Continuous (radialGauge S R) := by
  induction S using Finset.induction with
  | empty =>
    have h : radialGauge ∅ R = fun _ => 1/R := by funext u; simpa using radialGauge_active ∅ R u
    rw [h]; fun_prop
  | insert a S _ ih =>
    have h : radialGauge (insert a S) R = fun u => max (bisectorWeight a u) (radialGauge S R u) := by
      funext u
      apply le_antisymm
      · apply (gauge_le_iff ..).mpr
        refine ⟨(clip_weight_le S R u).trans (le_max_right ..),?_⟩
        intro b hb
        rcases Finset.mem_insert.mp hb with rfl|hb
        · exact le_max_left ..
        · exact (bisector_weight_le hb R u).trans (le_max_right ..)
      · apply max_le (bisector_weight_le (mem_insert_self ..) R u)
        exact (gauge_le_iff ..).mpr ⟨clip_weight_le ..,fun _ hb => bisector_weight_le (mem_insert_of_mem hb) R u⟩
    rw [h]
    exact (show Continuous (bisectorWeight a) by unfold bisectorWeight; fun_prop).max ih

theorem cellExit_continuous (S : Finset ℂ) {R : ℝ} (hR : 0<R) : Continuous (cellExit S R) :=
  (radialGauge_continuous S R).inv₀ (fun u => (radialGauge_pos S hR u).ne')

def facetDirections (S : Finset ℂ) (R : ℝ) (a : ℂ) := {u : ℂ | ‖u‖=1 ∧ 2*⟪cellExit S R u • u,a⟫_ℝ = ‖a‖^2}
def circleDirections (S : Finset ℂ) (R : ℝ) := {u : ℂ | ‖u‖=1 ∧ cellExit S R u = R}

theorem facetDirections_compact (S : Finset ℂ) {R : ℝ} (hR : 0<R) (a : ℂ) : IsCompact (facetDirections S R a) := by
  have hs : IsCompact {u : ℂ | ‖u‖=1} := by simpa [Metric.sphere,dist_zero_right] using isCompact_sphere (0:ℂ) 1
  apply hs.inter_right
  apply isClosed_eq _ continuous_const
  exact continuous_const.mul (((cellExit_continuous S hR).smul continuous_id).inner continuous_const)

theorem circleDirections_compact (S : Finset ℂ) {R : ℝ} (hR : 0<R) : IsCompact (circleDirections S R) := by
  have hs : IsCompact {u : ℂ | ‖u‖=1} := by simpa [Metric.sphere,dist_zero_right] using isCompact_sphere (0:ℂ) 1
  exact hs.inter_right (isClosed_eq (cellExit_continuous S hR) continuous_const)

def facetRayLength (a u : ℂ) := ‖a‖^2/(2*⟪u,a⟫_ℝ)
def facetRayPhase (a : ℂ) (m w : ℝ) (u : ℂ) := (facetAngle a (facetRayLength a u • u)-m)/w

theorem facetDirection_positive {S : Finset ℂ} {R : ℝ} (hR : 0<R) {a u : ℂ} (ha : a ≠ 0) (hu : u ∈ facetDirections S R a) :
    0<2*⟪u,a⟫_ℝ := by
  have h : 2*⟪cellExit S R u • u,a⟫_ℝ = ‖a‖^2 := hu.2
  rw [real_inner_smul_left] at h
  have he : cellExit S R u*(2*⟪u,a⟫_ℝ) = ‖a‖^2 := by linarith
  exact (mul_pos_iff_of_pos_left (cellExit_pos S hR u)).mp (he ▸ sq_pos_of_pos (norm_pos_iff.mpr ha))

theorem facetRayLength_eq {S : Finset ℂ} {R : ℝ} (hR : 0<R) {a u : ℂ} (ha : a ≠ 0) (hu : u ∈ facetDirections S R a) :
    facetRayLength a u = cellExit S R u := by
  have h : 2*⟪cellExit S R u • u,a⟫_ℝ = ‖a‖^2 := hu.2
  rw [real_inner_smul_left] at h
  exact (div_eq_iff (facetDirection_positive hR ha hu).ne').mpr (by linarith)

theorem facetRayLength_smooth (a : ℂ) {u : ℂ} (hu : 0<2*⟪u,a⟫_ℝ) : ContDiffAt ℝ ⊤ (facetRayLength a) u := by
  have h : ContDiffAt ℝ ⊤ (fun v : ℂ => 2*⟪v,a⟫_ℝ) u := contDiffAt_const.mul (contDiffAt_id.inner ℝ contDiffAt_const)
  exact contDiffAt_const.div h hu.ne'

theorem facetRayPhase_smooth (a : ℂ) (m w : ℝ) {u : ℂ} (hu : 0<2*⟪u,a⟫_ℝ) : ContDiffAt ℝ ⊤ (facetRayPhase a m w) u := by
  have hc : ContDiffAt ℝ ⊤ (fun v => facetRayLength a v • v) u := (facetRayLength_smooth a hu).smul contDiffAt_id
  have ht : ContDiff ℝ ⊤ (facetAngle a) := by
    unfold facetAngle facetParameter
    apply Real.contDiff_arctan.comp
    exact contDiff_const.mul (Complex.imCLM.contDiff.comp (contDiff_id.mul contDiff_const))
  exact ((ht.contDiffAt.comp u hc).sub contDiffAt_const).div_const w

end SphericalLogEnergy

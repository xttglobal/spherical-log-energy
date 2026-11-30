/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphericalTrialComparison
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology NNReal InnerProductSpace
namespace SphericalLogEnergy

def angularSeparation (x y : Point) := arccos ⟪(y:Space),(x:Space)⟫_ℝ

def geodesicExterior {N : ℕ} (X : Configuration N) (r : ℝ) := {y | ∀ i, r ≤ angularSeparation (X i) y}

theorem spherical_chord_eq_sin (x y : Point) :
    dist y x = 2*sin (angularSeparation x y/2) := by
  let a := angularSeparation x y
  have h0 : 0 ≤ a := arccos_nonneg _
  have hπ : a ≤ π := arccos_le_pi _
  have hI : |⟪(y:Space),(x:Space)⟫_ℝ| ≤ 1 := by
    simpa [norm_eq_of_mem_sphere] using abs_real_inner_le_norm (y:Space) (x:Space)
  have hc : cos a = ⟪(y:Space),(x:Space)⟫_ℝ := cos_arccos (abs_le.mp hI).1 (abs_le.mp hI).2
  have hs : 0 ≤ sin (a/2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (by norm_num) hs)).mp
  have he : cos a = 2*cos (a/2)^2-1 := by
    calc cos a = cos (2*(a/2)) := by congr 1; ring
         _ = _ := cos_two_mul _
  rw [spherical_chord_sq,← hc,he]
  nlinarith [sin_sq_add_cos_sq (a/2)]

theorem geodesicExterior_eq {N : ℕ} (X : Configuration N) {r : ℝ} (hr : r ∈ Icc 0 π) :
    geodesicExterior X r = capsExterior X (2*sin (r/2)) := by
  ext y
  apply forall_congr'
  intro i
  rw [spherical_chord_eq_sin]
  have a0 := arccos_nonneg ⟪(y:Space),(X i:Space)⟫_ℝ
  have aπ := arccos_le_pi ⟪(y:Space),(X i:Space)⟫_ℝ
  change r ≤ arccos _ ↔ 2*sin (r/2) ≤ 2*sin (arccos _/2)
  rw [mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<2),strictMonoOn_sin.le_iff_le (⟨by linarith [hr.1,pi_pos],by linarith [hr.2]⟩ : r/2 ∈ Icc (-(π/2)) (π/2))
    (⟨by linarith [pi_pos],by linarith⟩ : (arccos _)/2 ∈ Icc (-(π/2)) (π/2))]
  constructor <;> intro h <;> linarith

def geodesicExcisedEnergy {N : ℕ} (p : Point) (X : Configuration N) (G : Point → Space) (r : ℝ) :=
  (∫ y in geodesicExterior X r, ‖trialGradient X G y‖^2 ∂sphereArea p)/(2*π) - (N:ℝ)*log r⁻¹

theorem geodesic_renormalization {N : ℕ} (p : Point) (X : Configuration N) (G : Point → Space)
    {D : ℝ} (h : Tendsto (excisedTrialEnergy p X G) (𝓝[>] 0) (𝓝 D)) :
    Tendsto (geodesicExcisedEnergy p X G) (𝓝[>] 0) (𝓝 D) := by
  let t (r : ℝ) := 2*sin (r/2)
  have hsmall : ∀ᶠ r in 𝓝[>] (0:ℝ), 0<r ∧ r<π :=
    (show ∀ᶠ r in 𝓝[>] (0:ℝ),0<r from self_mem_nhdsWithin).and (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds pi_pos))
  have hpos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0<t r := hsmall.mono fun r hr => mul_pos (by norm_num)
    (sin_pos_of_pos_of_lt_pi (by linarith [hr.1]) (by linarith [hr.2,pi_pos]))
  have ht : Tendsto t (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa [t] using (show Continuous t by unfold t; fun_prop).continuousAt (x := 0)
      |>.continuousWithinAt (s := Ioi 0) |>.tendsto, hpos⟩
  have sinc : Tendsto (fun r : ℝ => sinc (r/2)) (𝓝[>] 0) (𝓝 1) := by
    have hc := Real.continuous_sinc.comp (continuous_id.div_const 2)
    simpa [Function.comp_def] using hc.continuousAt (x := 0) |>.continuousWithinAt (s := Ioi 0) |>.tendsto
  have hl : Tendsto (fun r : ℝ => (N:ℝ)*log (Real.sinc (r/2))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (sinc.log one_ne_zero).const_mul (N:ℝ)
  have hall := (h.comp ht).sub hl
  rw [sub_zero] at hall
  apply hall.congr'
  filter_upwards [hsmall,hpos] with r hr htr
  dsimp [geodesicExcisedEnergy,excisedTrialEnergy,Function.comp_def]
  rw [geodesicExterior_eq X ⟨hr.1.le,hr.2.le⟩,Real.sinc_of_ne_zero (by linarith [hr.1] : r/2 ≠ 0),
    show sin (r/2)/(r/2) = t r/r from by dsimp [t]; ring,log_div htr.ne' hr.1.ne',log_inv,log_inv]
  dsimp [t]
  ring

end SphericalLogEnergy

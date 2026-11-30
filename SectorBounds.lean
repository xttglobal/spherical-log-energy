/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Calibration
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.Pow

noncomputable section

namespace SphericalLogEnergy
namespace Sector

open Real Set

def cosUpper {K : Type*} [Field K] (x : K) : K :=
  1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320

def sinSeventh {K : Type*} [Field K] (x : K) : K :=
  x - x^3/6 + x^5/120 - x^7/5040

def sinLower {K : Type*} [Field K] [LinearOrder K] (x : K) : K :=
  if 0 ≤ x then sinSeventh x else sinSeventh x + x^9/362880

private theorem integrate_nonneg {f : ℝ → ℝ} (hf : Differentiable ℝ f) (h0 : f 0 = 0)
    (h : ∀ x, 0 ≤ x → 0 ≤ deriv f x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0) hf.continuous.continuousOn
    hf.differentiableOn (fun y hy => h y (interior_subset hy))
  simpa [h0] using hm (self_mem_Ici : (0:ℝ) ∈ Ici 0) hx hx

local macro "trig_deriv" : tactic =>
  `(tactic| simp (disch := fun_prop) [deriv_fun_add, deriv_fun_sub, div_eq_mul_inv,
    deriv_fun_mul, deriv_fun_pow, Real.deriv_cos, Real.deriv_sin])

private theorem cos_four {x : ℝ} (hx : 0 ≤ x) : cos x ≤ 1-x^2/2+x^4/24 := by
  apply sub_nonneg.mp
  apply integrate_nonneg (f := fun x => (1-x^2/2+x^4/24)-cos x) (by fun_prop) (by norm_num) _ hx
  intro y hy
  trig_deriv
  linarith [sin_ge_sub_cube hy]

private theorem sin_five {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x-x^3/6+x^5/120 := by
  apply sub_nonneg.mp
  apply integrate_nonneg (f := fun x => x-x^3/6+x^5/120-sin x) (by fun_prop) (by norm_num) _ hx
  intro y hy
  trig_deriv
  linarith [cos_four hy]

private theorem cos_six {x : ℝ} (hx : 0 ≤ x) : 1-x^2/2+x^4/24-x^6/720 ≤ cos x := by
  apply sub_nonneg.mp
  apply integrate_nonneg (f := fun x => cos x-(1-x^2/2+x^4/24-x^6/720)) (by fun_prop) (by norm_num) _ hx
  intro y hy
  trig_deriv
  linarith [sin_five hy]

private theorem sin_seven {x : ℝ} (hx : 0 ≤ x) : sinSeventh x ≤ sin x := by
  apply sub_nonneg.mp
  unfold sinSeventh
  apply integrate_nonneg (f := fun x => sin x-(x-x^3/6+x^5/120-x^7/5040)) (by fun_prop) (by norm_num) _ hx
  intro y hy
  trig_deriv
  linarith [cos_six hy]

theorem cos_upper {x : ℝ} (hx : 0 ≤ x) : cos x ≤ cosUpper x := by
  apply sub_nonneg.mp
  unfold cosUpper
  apply integrate_nonneg (f := fun x => (1-x^2/2+x^4/24-x^6/720+x^8/40320)-cos x)
    (by fun_prop) (by norm_num) _ hx
  intro y hy
  have h := sin_seven hy
  unfold sinSeventh at h
  trig_deriv
  linarith

private theorem sin_nine {x : ℝ} (hx : 0 ≤ x) : sin x ≤ sinSeventh x + x^9/362880 := by
  apply sub_nonneg.mp
  unfold sinSeventh
  apply integrate_nonneg (f := fun x => (x-x^3/6+x^5/120-x^7/5040+x^9/362880)-sin x)
    (by fun_prop) (by norm_num) _ hx
  intro y hy
  have h := cos_upper hy
  unfold cosUpper at h
  trig_deriv
  linarith

theorem sin_lower (x : ℝ) : sinLower x ≤ sin x := by
  unfold sinLower
  split_ifs with h
  · exact sin_seven h
  · have hn := sin_nine (x := -x) (by linarith)
    rw [sin_neg] at hn
    unfold sinSeventh at *
    linarith

structure Admissible (d m w : ℝ) : Prop where
  distance : 1 / sqrt π / 2 ≤ d
  midpoint : 0 ≤ m
  width : 0 ≤ w
  angle : m+w < π/2
  clipped : d ≤ clipRadius * cos (m+w)
  endpoint : (1 + sin (m-w)) / (2*π) ≤ d^2

theorem radius_enclosure :
    0.620403239401399732 ≤ clipRadius ∧ clipRadius ≤ 0.62040323940139975 := by
  have hlo : 1.732050807568877293527 ≤ sqrt 3 := le_sqrt_of_sq_le (by norm_num)
  have hhi : sqrt 3 ≤ 1.732050807568877293528 := sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  constructor
  · apply le_sqrt_of_sq_le
    apply (le_div_iff₀ (by positivity : 0 < 3*sqrt 3)).mpr
    linarith
  · apply sqrt_le_iff.mpr
    refine ⟨by norm_num, ?_⟩
    apply (div_le_iff₀ (by positivity : 0 < 3*sqrt 3)).mpr
    linarith

theorem separation_radius_lower :
    (1270441999115995 / 4503599627370496 : ℝ) ≤ 1 / sqrt π / 2 := by
  have hp : sqrt π ≤ 1.772453850905516028 := sqrt_le_iff.mpr ⟨by norm_num, by linarith [pi_lt_d20]⟩
  rw [le_div_iff₀ (by norm_num), le_div_iff₀ (sqrt_pos.mpr pi_pos)]
  linarith

theorem Admissible.angle_bound {d m w : ℝ} (h : Admissible d m w) :
    m+w ≤ 1.11 := by
  by_contra! ha
  have hc := cos_le_cos_of_nonneg_of_le_pi (by norm_num : (0:ℝ) ≤ 1.11)
    (by linarith [h.angle, pi_pos] : m+w ≤ π) ha.le
  have hq := cos_upper (by norm_num : (0:ℝ) ≤ 1.11)
  norm_num [cosUpper] at hq
  have hR := radius_enclosure
  have hd := mul_le_mul hc (le_refl clipRadius) (by linarith [hR.1])
    (cos_nonneg_of_mem_Icc ⟨by linarith [pi_gt_d2], by linarith [pi_gt_d2]⟩)
  nlinarith [h.clipped, separation_radius_lower.trans h.distance,
    mul_nonneg (sub_nonneg.mpr hq) (by linarith [hR.1] : 0 ≤ clipRadius)]

end Sector
end SphericalLogEnergy

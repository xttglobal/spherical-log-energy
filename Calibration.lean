/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphericalNormalization
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

noncomputable section

namespace SphericalLogEnergy

open Real

def background : ℝ := 1 / 2 - log 2

def bhs : ℝ := 2 * log 2 + log (2 / 3) / 2 + 3 * log (sqrt π / Gamma (1 / 3))

def baseline (N : ℕ) : ℝ := background * N ^ 2 - N / 2 * log N + bhs * N

def densityScale (N : ℕ) : ℝ := sqrt (N / (4 * π))

/-- Closed form of the lattice regular part from package A, Lemma 2.2. -/
def latticeConstant : ℝ := log (2 * π) + (log 2 - log 3) / 2 - 3 * log (Gamma (1 / 3))

theorem coefficient_shift : latticeConstant + log (4 * π) / 2 = bhs := by
  have hg : 0 < Gamma (1 / 3) := Gamma_pos_of_pos (by norm_num)
  unfold latticeConstant bhs
  rw [log_mul (by norm_num) pi_pos.ne', log_mul (by norm_num) pi_pos.ne',
    log_div (by norm_num) (by norm_num), log_div (sqrt_pos.mpr pi_pos).ne' hg.ne',
    log_sqrt pi_pos.le, show (4:ℝ) = 2^2 by norm_num, log_pow]
  ring

theorem scaled_constant {N : ℕ} (h : 0 < N) :
    N * (latticeConstant - log (densityScale N)) = -(N:ℝ)/2 * log N + bhs * N := by
  rw [densityScale, log_sqrt (by positivity),
    log_div (Nat.cast_ne_zero.mpr h.ne') (by positivity), ← coefficient_shift]
  ring

/-- Sum of the calibrated sector bounds, including the projected-area excess. -/
theorem flat_action_bound {N : ℕ} {α β γ area facets J : ℝ}
    (hα : -0.05 ≤ α) (hα' : α ≤ 0) (hγ : γ ≤ 0)
    (harea : area ≤ N + 11.73) (hfacets : facets ≤ 6 * N - 12)
    (hcal : α + 2 * π * β + 6 * γ = latticeConstant)
    (hJ : α * area + 2 * π * β * N + γ * facets ≤ J) :
    N * latticeConstant - 0.587 ≤ J := by
  have ha := mul_le_mul_of_nonpos_left harea hα'
  have hf := mul_le_mul_of_nonpos_left hfacets hγ
  rw [← hcal]
  linarith

def radiusSq : ℝ := 2 / (3 * sqrt 3)
def clipRadius : ℝ := sqrt radiusSq

theorem radiusSq_bounds : 0.38490017945975050 < radiusSq ∧ radiusSq < 0.38490017945975052 := by
  have lo : (1.7320508075688772935 : ℝ) ≤ sqrt 3 := le_sqrt_of_sq_le (by norm_num)
  have hi : sqrt 3 ≤ (1.7320508075688772936 : ℝ) := sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  unfold radiusSq
  constructor
  · apply (lt_div_iff₀ (by positivity)).2; linarith
  · apply (div_lt_iff₀ (by positivity)).2; linarith

theorem clipRadius_sq : clipRadius^2 = radiusSq := sq_sqrt (by linarith [radiusSq_bounds.1])

theorem chart_area_excess {N : ℕ} (hN : 3 ≤ N) :
    N * (1 + 4 * π * radiusSq / N) ^ (3 / 2 : ℝ) ≤ N + 11.73 := by
  have hn : (3:ℝ) ≤ N := by exact_mod_cast hN
  have hn' : (0:ℝ) < N := by linarith
  let x := 4 * π * radiusSq / N
  have hx : 0 ≤ x := div_nonneg (by linarith only [mul_pos pi_pos (by linarith [radiusSq_bounds.1] : 0 < radiusSq)]) hn'.le
  have hpx : π * radiusSq ≤ 3.141593 * 0.384901 :=
    mul_le_mul pi_lt_d6.le (by linarith [radiusSq_bounds.2]) (by linarith [radiusSq_bounds.1]) (by norm_num)
  have hroot : sqrt (1+x) ≤ 1.617 := sqrt_le_iff.mpr ⟨by norm_num, by
    dsimp [x]
    apply (le_sub_iff_add_le'.mp ?_)
    apply (div_le_iff₀ hn').mpr
    linarith⟩
  have hs := sq_sqrt (by linarith : 0 ≤ 1+x)
  have hs0 := sqrt_nonneg (1+x)
  have hlin : (1+x) * sqrt (1+x) - 1 ≤ 3/2*x*sqrt (1+x) := by
    nlinarith [mul_nonneg (sq_nonneg (sqrt (1+x)-1)) (by linarith : 0 ≤ sqrt (1+x)+2),
      congrArg (fun t : ℝ => t * sqrt (1+x)) hs]
  change (N:ℝ) * (1+x) ^ (3/2:ℝ) ≤ _
  rw [show (3/2:ℝ) = 1+(1/2:ℝ) by norm_num, rpow_add (by linarith), rpow_one, ← sqrt_eq_rpow]
  have hNx : (N:ℝ) * x = 4*π*radiusSq := by dsimp [x]; field_simp
  have hh := mul_le_mul_of_nonneg_left hlin hn'.le
  have h' := mul_le_mul_of_nonneg_left hroot (by positivity : 0 ≤ (N:ℝ)*x)
  nlinarith [show (N:ℝ)*x*1.617 ≤ 4*(3.141593 * 0.384901)*1.617 by rw [hNx]; linarith]

theorem dirichlet_transfer_constant :
    2 * π * (450 * clipRadius^2 + 80660000 * clipRadius^6 / 6) < 4817583.975 := by
  rw [show clipRadius^6 = (clipRadius^2)^3 by ring, clipRadius_sq]
  have hr := radiusSq_bounds
  have hπ : π < 3.14159265358979323847 := pi_lt_d20
  apply lt_of_le_of_lt (b := (2 * 3.14159265358979323847 *
    (450 * 0.38490017945975052 + 80660000 * 0.38490017945975052^3 / 6) : ℝ))
  · have : 0 ≤ radiusSq := by linarith [hr.1]
    gcongr <;> linarith [hr.2]
  · norm_num

theorem mass_transfer_constant :
    12 * π * (2 * π * clipRadius^4 * (-log clipRadius / 4 + 1/16 + 9)) < 322.209 := by
  have hr : 0.6204032 ≤ clipRadius := le_sqrt_of_sq_le (by linarith [radiusSq_bounds.1])
  have he := sum_le_exp_of_nonneg (by norm_num : 0 ≤ (0.4774:ℝ)) 9
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  have hlog : -log clipRadius ≤ 0.4774 := by
    rw [← log_inv, log_le_iff_le_exp (by positivity)]
    rw [inv_le_comm₀ (by positivity) (by positivity)]
    apply le_trans _ hr
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  rw [show clipRadius^4 = (clipRadius^2)^2 by ring, clipRadius_sq]
  have hR : 0 ≤ radiusSq := by linarith [radiusSq_bounds.1]
  have h₁ : 0 ≤ -log clipRadius := neg_nonneg.mpr (log_nonpos (by linarith)
    (sqrt_le_iff.mpr ⟨by norm_num, by linarith [radiusSq_bounds.2]⟩))
  apply lt_of_le_of_lt (b := (12 * 3.141593 * (2 * 3.141593 * 0.38490018^2 * (0.4774 / 4 + 1/16 + 9)):ℝ))
  · gcongr <;> linarith [pi_lt_d6, radiusSq_bounds.2]
  · norm_num

end SphericalLogEnergy

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Separation
import Calibration
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section

namespace SphericalLogEnergy

open Filter Real
open scoped Topology Asymptotics

/-- Manuscript Theorem A. -/
def TheoremA : Prop := ∀ N : ℕ, 3 ≤ N → ∀ X : Configuration N,
  Separated X (2 / sqrt N) → baseline N - 5000000 ≤ orderedEnergy X

/-- Manuscript Theorem B. -/
def TheoremB : Prop := ∀ N : ℕ, 3 ≤ N → baseline N - 5000000 ≤ minimumEnergy N

/-- Manuscript Corollary C in little-o form. -/
def CorollaryC : Prop :=
  (fun N : ℕ => minimumEnergy N - baseline N) =o[atTop] (fun N => (N:ℝ))

theorem theoremB_of_A (hA : TheoremA) : TheoremB := by
  intro N hN
  obtain ⟨X, hm⟩ := exists_minimizer N
  rw [hm.minimumEnergy_eq]
  apply hA N hN X
  intro i j hij
  apply le_trans _ (minimizer_separation hN hm i j hij)
  apply div_le_div_of_nonneg_left (by norm_num) (sqrt_pos.mpr ?_) (sqrt_le_sqrt (by linarith))
  have : (3:ℝ) ≤ N := by exact_mod_cast hN
  linarith

def normalizedCoefficient (N : ℕ) : ℝ :=
  (minimumEnergy N - background * N^2 + N/2 * log N) / N

/-- The asymptotic input of Bétermin–Sandier, Theorem 1.5 and §7.3,
in ordered-pair normalization. -/
def BeterminSandierUpper : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, normalizedCoefficient N < bhs + ε

theorem coefficient_tendsto_of_bounds (hB : TheoremB) (hu : BeterminSandierUpper) :
    Tendsto normalizedCoefficient atTop (𝓝 bhs) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ht := (Metric.tendsto_nhds.mp (tendsto_const_div_atTop_nhds_zero_nat (5000000:ℝ))) ε hε
  filter_upwards [eventually_ge_atTop 3, hu ε hε, ht] with N hN hupper hsmall
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hsmall
  rw [Real.dist_eq, abs_lt]
  refine ⟨?_, by linarith⟩
  have hl := hB N hN
  unfold baseline at hl
  have h : bhs - 5000000 / N ≤ normalizedCoefficient N := by
    unfold normalizedCoefficient
    rw [le_div_iff₀ hn]
    field_simp [hn.ne']
    linarith
  linarith

theorem corollaryC_of_bounds (hB : TheoremB) (hu : BeterminSandierUpper) : CorollaryC := by
  apply (Asymptotics.isLittleO_iff_tendsto' ?_).mpr
  · have h := (coefficient_tendsto_of_bounds hB hu).sub_const bhs
    rw [sub_self] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    dsimp [normalizedCoefficient, baseline]
    field_simp
    ring
  · filter_upwards [eventually_ge_atTop 1] with N hN
    simp [(show N ≠ 0 by omega)]

/-- The diameter estimate suffices in this finite range, even without the
separation condition. -/
theorem lower_bound_through_3157 {N : ℕ} (hN : 3 ≤ N) (hmax : N ≤ 3157)
    (X : Configuration N) : baseline N - 5000000 ≤ orderedEnergy X := by
  have hg : 1 ≤ Gamma (1/3) := by
    simpa using Gamma_strictAntiOn_Ioc.antitoneOn
      (show (1/3:ℝ) ∈ Set.Ioc 0 1 by norm_num) (show (1:ℝ) ∈ Set.Ioc 0 1 by simp)
      (by norm_num : (1/3:ℝ) ≤ 1)
  have hπ : sqrt π ≤ 2 := sqrt_le_iff.mpr ⟨by norm_num, by linarith [pi_lt_four]⟩
  have hlg := log_le_log (div_pos (sqrt_pos.mpr pi_pos) (by linarith : 0 < Gamma (1/3)))
    (show sqrt π / Gamma (1/3) ≤ 2 by apply (div_le_iff₀ (by linarith)).mpr; linarith)
  have hl2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have hbhs : bhs ≤ 5 := by
    unfold bhs
    linarith [log_nonpos (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num : (2:ℝ)/3 ≤ 1)]
  have hlog : 0 ≤ log 2 := log_nonneg (by norm_num)
  have hd (i j : Fin N) : -log 2 ≤ -log (dist (X i) (X j)) := by
    have h := dist_triangle (X i : Space) 0 (X j : Space)
    rw [dist_zero_right, dist_zero_left, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere] at h
    rcases eq_or_lt_of_le (dist_nonneg (x := X i) (y := X j)) with hzero | hpos
    · simp [← hzero, hlog]
    · exact neg_le_neg (log_le_log hpos (by exact_mod_cast h))
  have hl : ∑ i : Fin N, ∑ _j ∈ Finset.univ.erase i, -log 2 ≤ orderedEnergy X :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hd i j
  simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hl
  rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at hl
  have hlo : (3:ℝ) ≤ N := by exact_mod_cast hN
  have hhi : (N:ℝ) ≤ 3157 := by exact_mod_cast hmax
  have hlN : 0 ≤ log N := log_nonneg (by linarith)
  have hSq := pow_le_pow_left₀ (Nat.cast_nonneg N : 0 ≤ (N:ℝ)) hhi 2
  unfold baseline background
  nlinarith [mul_nonneg (Nat.cast_nonneg N) hlN,
    mul_nonneg (Nat.cast_nonneg N) (sub_nonneg.mpr hbhs),
    mul_nonneg (Nat.cast_nonneg N) hlog]

theorem minimum_lower_bound_through_3157 {N : ℕ} (hN : 3 ≤ N) (hmax : N ≤ 3157) :
    baseline N - 5000000 ≤ minimumEnergy N := by
  obtain ⟨X, hm⟩ := exists_minimizer N
  rw [hm.minimumEnergy_eq]
  exact lower_bound_through_3157 hN hmax X

end SphericalLogEnergy

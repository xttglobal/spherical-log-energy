/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SectorNome

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Triangular Finset

def logPartial (y : ℝ) (K : ℕ) :=
  -∑ i ∈ range K, y^(i+1)/(i+1)

private theorem nome_abs_small : |nome| ≤ 1/200 := by
  obtain ⟨hl,hu⟩ := nome_interval
  norm_num [nomeLo,nomeHi] at hl hu
  rw [abs_le]
  constructor <;> linarith

private theorem nome_pow_bound (n : ℕ) :
    |nome^(n+1)| ≤ (1/200:ℝ)^(n+1) ∧ |nome^(n+1)| ≤ 1/200 := by
  rw [abs_pow]
  have h := pow_le_pow_left₀ (abs_nonneg _) nome_abs_small (n+1)
  exact ⟨h,h.trans (by
    calc (1/200:ℝ)^(n+1) = (1/200)^n*(1/200) := pow_succ _ _
         _ ≤ 1*(1/200) := mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
         _ = _ := one_mul _)⟩

private theorem log_partial_error {y : ℝ} (hy : |y| ≤ 1/200) (K : ℕ) :
    |log (1-y)-logPartial y K| ≤ 2*|y|^(K+1) := by
  have hp : 0 < 1-|y| := by linarith
  have h := abs_log_sub_add_sum_range_le (by linarith : |y|<1) K
  rw [logPartial,sub_neg_eq_add,add_comm]
  apply h.trans
  apply (div_le_iff₀ hp).mpr
  nlinarith only [mul_nonneg (pow_nonneg (abs_nonneg y) (K+1))
    (show 0 ≤ 1-2*|y| by linarith)]

def etaLogFinite : ℝ := -π*sqrt 3/24+∑ n ∈ range 12, logPartial (nome^(n+1)) 12

/-- The logarithmic eta value is approximated without any imported special-value identity. -/
theorem etaLogFinite_error : |log ‖ModularForm.eta tau‖-etaLogFinite| ≤ 1/10^28 := by
  let f (n : ℕ) := log (1-nome^(n+1))
  have htail := (hasSum_nat_add_iff' (f := f) 12).mpr summable_log_factors.hasSum
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/200)
    (by norm_num : (1/200:ℝ)<1)).mul_left (2*(1/200)^13)
  have hh (n : ℕ) : ‖f (n+12)‖ ≤ 2*(1/200)^13*(1/200)^n := by
    have h := log_partial_error (nome_pow_bound (n+12)).2 0
    simp only [logPartial,sum_range_zero,neg_zero,sub_zero,Nat.zero_add,pow_one] at h
    apply (le_trans h (mul_le_mul_of_nonneg_left (nome_pow_bound (n+12)).1 (by norm_num))).trans_eq
    rw [show n+12+1=n+13 by omega,pow_add]; ring
  have ht := htail.norm_le_of_bounded hg hh
  have hsmall (i : ℕ) : |f i-logPartial (nome^(i+1)) 12| ≤ 2*(1/200)^13 := by
    exact (log_partial_error (nome_pow_bound i).2 12).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (nome_pow_bound i).2 13) (by norm_num))
  have hsum := (Finset.abs_sum_le_sum_abs
    (fun i => f i-logPartial (nome^(i+1)) 12) (range 12)).trans
    (sum_le_sum (fun i _ => hsmall i))
  rw [sum_sub_distrib] at hsum
  simp only [sum_const,card_range,nsmul_eq_mul] at hsum
  rw [log_norm_eta,etaLogFinite,add_sub_add_left_eq_sub]
  exact ((abs_sub_le (∑' n, f n) (∑ n ∈ range 12, f n) _).trans (add_le_add ht hsum)).trans (by norm_num)

end SphericalLogEnergy.Sector

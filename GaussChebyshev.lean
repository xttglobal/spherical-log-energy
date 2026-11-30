/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussWeights
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Normed.Group.InfiniteSum

noncomputable section
namespace SphericalLogEnergy.Gauss
open Finset Set MeasureTheory Polynomial Polynomial.Chebyshev

theorem chebyshev_norm {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) (n : ℕ) :
    ‖(T ℂ (n:ℤ)).eval (x:ℂ)‖ ≤ 1 := by
  rw [← complex_ofReal_eval_T,Complex.norm_real,Real.norm_eq_abs]
  rw [← Real.cos_arccos hx.1 hx.2, T_real_cos]
  exact abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩

def chebyshevSum (a : ℕ → ℂ) (N : ℕ) : ℂ[X] :=
  ∑ n ∈ range N, C (a n)*T ℂ (n:ℤ)

theorem chebyshevSum_degree (a : ℕ → ℂ) {N : ℕ} (hN : 0 < N) :
    (chebyshevSum a N).natDegree < N := by
  apply (Nat.lt_iff_le_pred hN).mpr
  apply natDegree_sum_le_of_forall_le
  intro i hi
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_T, Int.natAbs_natCast]
  have := mem_range.mp hi
  omega

theorem chebyshev_truncation {a : ℕ → ℂ} {f : ℝ → ℂ} {M q : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (ha : ∀ n, ‖a n‖ ≤ 2*M*q^n)
    (hf : ∀ x ∈ Icc (-1:ℝ) 1, HasSum (fun n : ℕ => a n*(T ℂ (n:ℤ)).eval (x:ℂ)) (f x))
    (N : ℕ) {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    ‖f x-(chebyshevSum a N).eval (x:ℂ)‖ ≤ (2*M*q^N)*(1-q)⁻¹ := by
  have htail := (hasSum_nat_add_iff' N).mpr (hf x hx)
  simp only [chebyshevSum,eval_finsetSum,eval_mul,eval_C]
  apply htail.norm_le_of_bounded ((hasSum_geometric_of_lt_one hq hq').mul_left (2*M*q^N))
  intro n
  rw [norm_mul]
  calc
    _ ≤ ‖a (n+N)‖ := mul_le_of_le_one_right (norm_nonneg _) (chebyshev_norm hx _)
    _ ≤ _ := (ha (n+N)).trans_eq (by rw [pow_add]; ring)

theorem quadrature_chebyshev_error {a : ℕ → ℂ} {f : ℝ → ℂ} {M q : ℝ}
    (hi : IntervalIntegrable f volume (-1) 1) (hq : 0 ≤ q) (hq' : q < 1)
    (ha : ∀ n, ‖a n‖ ≤ 2*M*q^n)
    (hf : ∀ x ∈ Icc (-1:ℝ) 1, HasSum (fun n : ℕ => a n*(T ℂ (n:ℤ)).eval (x:ℂ)) (f x)) :
    ‖(∫ x in (-1:ℝ)..1, f x)-∑ i, (weight i:ℂ)*f (node i)‖ ≤ 4*((2*M*q^192)*(1-q)⁻¹) := by
  apply quadrature_error f hi (chebyshevSum a 192).coeff
  intro x hx
  rw [← Polynomial.eval_eq_sum_range' (chebyshevSum_degree a (by decide : 0 < 192))]
  exact chebyshev_truncation hq hq' ha hf 192 hx

end SphericalLogEnergy.Gauss

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussPolynomial
import GaussWeightData
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section

namespace SphericalLogEnergy.Gauss
open Polynomial Finset Set MeasureTheory

def divided (t : ℝ) : ℝ[X] := ∑ j ∈ range 97, ∑ k ∈ range j,
  C ((coefficient j:ℝ) * t^k) * X^(j-1-k)

theorem natDegree_divided (t : ℝ) : (divided t).natDegree ≤ 95 := by
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (by have := mem_range.mp hj; omega)

theorem divided_eval (t x : ℝ) : (divided t).eval x =
    ∑ j ∈ range 97, (coefficient j:ℝ) * ∑ k ∈ range j, t^k*x^(j-1-k) := by
  simp [divided, Polynomial.eval_finsetSum, mul_sum, mul_assoc]

theorem divided_identity (t x : ℝ) : (divided t).eval x * (t-x) = legendre.eval t-legendre.eval x := by
  rw [divided_eval, sum_mul, legendre_eval, legendre_eval, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [mul_assoc, geom_sum₂_mul, mul_sub]

def slopePolynomial (t : ℝ) : ℝ :=
  ∑ k ∈ range 96, (((k+1 : ℕ) : ℤ)*coefficient (k+1) : ℤ) * t^k

theorem divided_diagonal (t : ℝ) : (divided t).eval t = slopePolynomial t := by
  rw [divided_eval, slopePolynomial, show 97 = 96+1 by decide, sum_range_succ']
  simp only [range_zero, sum_empty, mul_zero, add_zero]
  apply sum_congr rfl
  intro j _
  have eqn (k : ℕ) (hk : k ∈ range (j+1)) : t^k*t^(j+1-1-k) = t^j := by
    rw [← pow_add]
    congr 1
    have := mem_range.mp hk
    omega
  rw [sum_congr rfl eqn]
  simp
  <;> ring

def traceCoefficient (k : ℕ) : ℚ := ∑ j ∈ range 97,
  if k < j then (coefficient j:ℚ) / ((j-k:ℕ):ℚ) else 0

def weightScale : ℤ := Nat.factorial 96
theorem weightScale_pos : 0 < weightScale := Int.natCast_pos.mpr (Nat.factorial_pos _)

set_option maxHeartbeats 0 in
theorem trace_coefficients : ∀ k : Fin 96,
    (traceNumerators[k.val]! : ℚ) = weightScale * traceCoefficient k := by decide +kernel

private theorem triangle_swap (f : ℕ → ℕ → ℝ) :
    ∑ j ∈ range 97, ∑ k ∈ range j, f j k =
    ∑ k ∈ range 96, ∑ j ∈ range 97, if k < j then f j k else 0 := by
  rw [sum_comm (s := range 96)]
  apply sum_congr rfl
  intro j hj
  have h : (range 96).filter (· < j) = range j := by
    ext k
    simp only [mem_filter, Finset.mem_range]
    have := mem_range.mp hj
    omega
  rw [← sum_filter, h]

theorem integrated_divided (t : ℝ) : (∫ x in (0:ℝ)..1, (divided t).eval x) =
    ∑ k ∈ range 96, (traceCoefficient k : ℝ)*t^k := by
  have e (x : ℝ) : (divided t).eval x =
      ∑ j ∈ range 97, ∑ k ∈ range j, ((coefficient j:ℝ)*t^k)*x^(j-1-k) := by
    simp [divided, Polynomial.eval_finsetSum]
  rw [intervalIntegral.integral_congr (fun x _ => e x)]
  rw [intervalIntegral.integral_finsetSum (fun j _ => (by fun_prop : Continuous
    (fun x : ℝ => ∑ k ∈ range j, ((coefficient j:ℝ)*t^k)*x^(j-1-k))).intervalIntegrable ..)]
  have I (j : ℕ) : (∫ x in (0:ℝ)..1, ∑ k ∈ range j, ((coefficient j:ℝ)*t^k)*x^(j-1-k)) =
      ∑ k ∈ range j, (coefficient j:ℝ)/((j-k:ℕ):ℝ)*t^k := by
    rw [intervalIntegral.integral_finsetSum (fun k _ => (by fun_prop : Continuous
      (fun x : ℝ => ((coefficient j:ℝ)*t^k)*x^(j-1-k))).intervalIntegrable ..)]
    apply sum_congr rfl
    intro k hk
    have hn : j-1-k+1 = j-k := by have := mem_range.mp hk; omega
    rw [intervalIntegral.integral_const_mul, integral_pow]
    push_cast [← hn]
    simp
    <;> ring
  simp_rw [I]
  rw [triangle_swap]
  apply sum_congr rfl
  intro k _
  simp only [traceCoefficient, Rat.cast_sum, sum_mul]
  apply sum_congr rfl
  intro j _
  split_ifs <;> push_cast <;> simp

end SphericalLogEnergy.Gauss

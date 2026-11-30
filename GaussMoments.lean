/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussPolynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section

namespace SphericalLogEnergy.Gauss

open Polynomial Finset Set MeasureTheory

def rationalMoment (k : ℕ) : ℚ :=
  ∑ j ∈ range 97, (coefficient j : ℚ) / (j+k+1 : ℕ)

set_option maxHeartbeats 0 in
theorem rational_moments_zero : ∀ k : Fin 96, rationalMoment k = 0 := by decide +kernel

theorem monomial_orthogonal {k : ℕ} (hk : k < 96) :
    ∫ x in (0:ℝ)..1, legendre.eval x * x^k = 0 := by
  have moment := congrArg (Rat.cast : ℚ → ℝ) (rational_moments_zero ⟨k,hk⟩)
  simp [rationalMoment] at moment
  simp_rw [legendre_eval, sum_mul, mul_assoc, ← pow_add]
  rw [intervalIntegral.integral_finsetSum (fun j _ => (by fun_prop : Continuous
    (fun x : ℝ => (coefficient j : ℝ)*x^(j+k))).intervalIntegrable ..)]
  simp_rw [intervalIntegral.integral_const_mul, integral_pow]
  simpa [div_eq_mul_inv] using moment

theorem orthogonal {q : ℝ[X]} (hq : q.natDegree < 96) :
    ∫ x in (0:ℝ)..1, legendre.eval x * q.eval x = 0 := by
  have hx (x : ℝ) : legendre.eval x*q.eval x =
      ∑ k ∈ range 96, q.coeff k * (legendre.eval x*x^k) := by
    conv_lhs => rw [q.as_sum_range_C_mul_X_pow' hq]
    simp [Polynomial.eval_finsetSum, mul_sum, mul_left_comm]
  simp_rw [hx]
  rw [intervalIntegral.integral_finsetSum (fun k _ => (by fun_prop : Continuous
    (fun x : ℝ => q.coeff k*(legendre.eval x*x^k))).intervalIntegrable ..)]
  apply sum_eq_zero
  intro k hk
  rw [intervalIntegral.integral_const_mul, monomial_orthogonal (mem_range.mp hk), mul_zero]

end SphericalLogEnergy.Gauss

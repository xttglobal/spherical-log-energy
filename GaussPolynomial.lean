/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Tactic

noncomputable section

namespace SphericalLogEnergy.Gauss

open Polynomial Finset Set

def legendre : ℝ[X] := (shiftedLegendre 96).map (Int.castRingHom ℝ)

def coefficient (k : ℕ) : ℤ :=
  (-1)^k * Nat.fast_choose 96 k * Nat.fast_choose (96+k) 96

theorem legendre_eval (x : ℝ) :
    legendre.eval x = ∑ k ∈ range 97, (coefficient k : ℝ)*x^k := by
  simp [legendre, shiftedLegendre, Polynomial.map_sum, Polynomial.eval_finsetSum, coefficient, ← Nat.choose_eq_fast_choose]


@[simp] theorem degree_legendre : legendre.degree = 96 := by
  unfold legendre
  rw [degree_map_eq_of_injective (Int.cast_injective (α := ℝ))]
  exact degree_shiftedLegendre 96

theorem legendre_ne_zero : legendre ≠ 0 := fun h => by
  simpa [h] using degree_legendre

end SphericalLogEnergy.Gauss

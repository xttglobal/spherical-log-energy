/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Uniform-background normalization for the ordered-pair logarithmic energy
on the unit two-sphere. The latitude variable is the cosine of colatitude. -/

namespace SphericalLogEnergy

open Real

/-- The uniform latitude integral of the negative logarithm of chord length. -/
theorem latitudeIntegral :
    (∫ t in (-1 : ℝ)..1, -Real.log (Real.sqrt (2 - 2 * t)) / 2) =
      1 / 2 - Real.log 2 := by
  calc
    _ = ∫ t in (-1 : ℝ)..1, (-1 / 4 : ℝ) * Real.log (2 - 2 * t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      dsimp only
      rw [Real.log_sqrt (by linarith [ht.2])]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_mul Real.log (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num [integral_log]
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      ring

end SphericalLogEnergy

#print axioms SphericalLogEnergy.latitudeIntegral

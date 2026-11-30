/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussBrackets
import GaussWeightData
noncomputable section
namespace SphericalLogEnergy.Gauss
open Finset

def evalIntCoefficients (f : ℕ → ℤ) (t : ℝ) : ℝ :=
  ∑ k ∈ range 96, (f k:ℝ)*t^k

def roundedLower (z : ℤ) : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n+1, f =>
    let b := roundedLower z n (fun k => f (k+1))
    f 0 + b*(if 0 ≤ b then z else z+1)/denominator

theorem roundedLower_le {z : ℤ} (hz : 0 ≤ z) {t : ℝ}
    (hl : (z:ℝ)/denominator ≤ t) (hh : t ≤ ((z:ℝ)+1)/denominator)
    (n : ℕ) (f : ℕ → ℤ) : (roundedLower z n f:ℝ) ≤ ∑ k ∈ range n, (f k:ℝ)*t^k := by
  have hD : 0 < (denominator:ℝ) := by norm_num [denominator]
  have hD' : denominator ≠ 0 := by norm_num [denominator]
  have hz' : (0:ℝ) ≤ z := by exact_mod_cast hz
  have ht := (div_nonneg hz' hD.le).trans hl
  induction n generalizing f with
  | zero => simp [roundedLower]
  | succ n ih =>
    let g := fun k => f (k+1)
    let b := roundedLower z n g
    let a := if 0 ≤ b then z else z+1
    have hq : (((b*a)/denominator:ℤ):ℝ) ≤ ((b:ℝ)*(a:ℝ))/denominator := by
      apply (le_div_iff₀ hD).mpr
      exact_mod_cast Int.ediv_mul_le (b*a) hD'
    have ha : (b:ℝ)*((a:ℝ)/denominator) ≤ (b:ℝ)*t := by
      dsimp only [a]
      split_ifs with hb
      · exact mul_le_mul_of_nonneg_left hl (by exact_mod_cast hb)
      · push_cast
        exact mul_le_mul_of_nonpos_left hh (by exact_mod_cast le_of_not_ge hb)
    rw [mul_div_assoc] at hq
    have he := (hq.trans ha).trans (mul_le_mul_of_nonneg_right (ih g) ht)
    change ((f 0 + b*a/denominator:ℤ):ℝ) ≤ _
    rw [Int.cast_add, sum_range_succ']
    simp only [pow_zero, mul_one, pow_succ, ← mul_assoc]
    rw [← sum_mul]
    linarith only [he]

def clearedLower (f : ℕ → ℤ) (z : ℤ) : ℤ := roundedLower z 96 f

theorem clearedLower_sound (f : ℕ → ℤ) (z : ℤ) (hz : 0 ≤ z) {t : ℝ}
    (hl : (z:ℝ)/denominator ≤ t) (hh : t ≤ ((z:ℝ)+1)/denominator)
    (hcheck : 0 < clearedLower f z) : 0 < evalIntCoefficients f t := by
  exact lt_of_lt_of_le (by exact_mod_cast hcheck) (roundedLower_le hz hl hh 96 f)

def slopeCoeff (k : ℕ) : ℤ := ((k+1:ℕ):ℤ)*coefficient (k+1)
def orientation (i : ℕ) : ℤ := if i % 2 = 0 then 1 else -1

def differenceCoeff (s : ℤ) (w : ℚ) (k : ℕ) : ℤ :=
  s * (2*(w.den:ℤ)*traceNumerators[k]! - w.num * (Nat.factorial 96:ℤ) * slopeCoeff k)

def checkWeight (i : ℕ) : Bool :=
  let r := data[i]!
  decide (0 < clearedLower (differenceCoeff (orientation i) r.weightLo) r.shiftedNumerator ∧
    0 < clearedLower (differenceCoeff (-orientation i) r.weightHi) r.shiftedNumerator ∧
    r.weightLo < r.weightHi)

set_option maxHeartbeats 0 in
theorem all_weights_checked : ∀ i : Fin 96, checkWeight i = true := by decide +kernel

end SphericalLogEnergy.Gauss

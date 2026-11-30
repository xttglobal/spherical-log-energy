/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussData
import GaussPolynomial

noncomputable section

namespace SphericalLogEnergy.Gauss

open Polynomial Finset Set

def denominator : ℤ := 2^384

def clearedValue (z : ℤ) : ℤ :=
  ∑ k ∈ range 97, coefficient k * z^k * denominator^(96-k)

theorem clearedValue_eq (z : ℤ) :
    (clearedValue z : ℝ) = legendre.eval (z / (denominator:ℝ)) * (denominator:ℝ)^96 := by
  have hD : (denominator:ℝ) ≠ 0 := by norm_num [denominator]
  rw [legendre_eval, sum_mul, clearedValue, Int.cast_sum]
  apply sum_congr rfl
  intro k hk
  replace hk : k ≤ 96 := by simpa [Nat.lt_succ_iff] using hk
  rw [show (96:ℕ) = k+(96-k) by omega] at ⊢
  simp only [Int.cast_mul, Int.cast_pow, div_pow, pow_add, Nat.add_sub_cancel_left]
  field_simp

def shiftedLo (r : NodeData) : ℝ := r.shiftedNumerator / (denominator:ℝ)
def shiftedHi (r : NodeData) : ℝ := (r.shiftedNumerator+1) / (denominator:ℝ)

def NodeData.encloses (r : NodeData) : Bool :=
  decide (clearedValue r.shiftedNumerator * clearedValue (r.shiftedNumerator+1) < 0 ∧
    r.nodeLo ≤ 2*(r.shiftedNumerator:ℚ)/denominator-1 ∧
    2*((r.shiftedNumerator:ℚ)+1)/denominator-1 ≤ r.nodeHi ∧
    0 ≤ r.shiftedNumerator ∧ r.shiftedNumerator+1 ≤ denominator)

theorem root_exists (r : NodeData) (h : r.encloses = true) :
    ∃ t ∈ Icc (shiftedLo r) (shiftedHi r), legendre.eval t = 0 := by
  obtain ⟨hs, _, _, _, _⟩ := of_decide_eq_true h
  have hs' : (clearedValue r.shiftedNumerator:ℝ)*(clearedValue (r.shiftedNumerator+1):ℝ) < 0 := by
    exact_mod_cast hs
  rw [clearedValue_eq, clearedValue_eq] at hs'
  have hp : 0 < (denominator:ℝ)^96 := by norm_num [denominator]
  have hl : shiftedLo r ≤ shiftedHi r := by unfold shiftedLo shiftedHi; exact div_le_div_of_nonneg_right (by linarith) (by norm_num [denominator])
  simp only [Int.cast_add, Int.cast_one] at hs'
  change legendre.eval (shiftedLo r) * _ * (legendre.eval (shiftedHi r) * _) < 0 at hs'
  rcases mul_neg_iff.mp hs' with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact intermediate_value_Icc' hl legendre.continuous.continuousOn
      ⟨(neg_of_mul_neg_left h₂ hp.le).le, (pos_of_mul_pos_left h₁ hp.le).le⟩
  · exact intermediate_value_Icc hl legendre.continuous.continuousOn
      ⟨(neg_of_mul_neg_left h₁ hp.le).le, (pos_of_mul_pos_left h₂ hp.le).le⟩

set_option maxHeartbeats 0 in
theorem all_nodes_enclosed : ∀ i : Fin 96, (data[i.val]!).encloses = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem node_brackets_disjoint : ∀ i j : Fin 96, i < j →
    data[j.val]!.nodeHi < data[i.val]!.nodeLo := by decide +kernel

end SphericalLogEnergy.Gauss

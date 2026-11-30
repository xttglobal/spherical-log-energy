/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussError
import GaussDivided
import GaussWeightChecks

noncomputable section

namespace SphericalLogEnergy.Gauss
open Polynomial Finset Set MeasureTheory

theorem weight_slope (i : Fin 96) : weight i * slopePolynomial (root i) =
    2 * ∫ x in (0:ℝ)..1, (divided (root i)).eval x := by
  let t := root i
  have h := shifted_exact ((natDegree_divided t).trans (by decide : 95 ≤ 191))
  have vanish (j : Fin 96) (hj : j ≠ i) : (divided t).eval (root j) = 0 := by
    have e := divided_identity t (root j)
    rw [show legendre.eval t = 0 from (root_spec i).2, (root_spec j).2, sub_zero] at e
    exact (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr (root_strictAnti.injective.ne hj.symm))
  rw [sum_eq_single i (fun j _ hj => by rw [vanish j hj, mul_zero]) (by simp),
    show root i = t from rfl, divided_diagonal] at h
  change 2*shiftedWeight i * slopePolynomial t = 2 * ∫ x in (0:ℝ)..1, (divided t).eval x
  rw [h, mul_assoc]

theorem eval_difference (s : ℤ) (w : ℚ) (t : ℝ) :
    evalIntCoefficients (differenceCoeff s w) t =
    s * (2*(w.den:ℝ)*weightScale*(∫ x in (0:ℝ)..1, (divided t).eval x) -
      w.num*weightScale*slopePolynomial t) := by
  rw [integrated_divided, slopePolynomial, evalIntCoefficients]
  simp_rw [mul_sum, ← sum_sub_distrib]
  rw [mul_sum]
  apply sum_congr rfl
  intro k hk
  have hq := congrArg (Rat.cast : ℚ → ℝ) (trace_coefficients ⟨k,mem_range.mp hk⟩)
  push_cast at hq
  simp only [differenceCoeff, slopeCoeff, Int.cast_mul, Int.cast_sub, Int.cast_ofNat,
    Int.cast_natCast]
  change (traceNumerators[k]!:ℝ) = _ at hq
  rw [hq]
  push_cast
  dsimp only [weightScale]
  push_cast
  ring

private theorem checked_difference_sign (i : Fin 96) (s : ℤ) (w : ℚ)
    (h : 0 < clearedLower (differenceCoeff s w) data[i.val]!.shiftedNumerator) :
    0 < (s:ℝ)*slopePolynomial (root i)*(weight i-(w:ℝ)) := by
  obtain ⟨_,_,_,hz,_⟩ := of_decide_eq_true (all_nodes_enclosed i)
  obtain ⟨⟨hl,hh⟩,_⟩ := root_spec i
  have hp := clearedLower_sound _ _ hz hl hh h
  rw [eval_difference] at hp
  have he := weight_slope i
  have hw : (w.den:ℝ) ≠ 0 := by exact_mod_cast w.den_nz
  have hwn : (w.num:ℝ) = w.den*(w:ℝ) := by rw [Rat.cast_def]; field_simp
  rw [hwn] at hp
  have hs : 0 < (weightScale:ℝ) := by exact_mod_cast weightScale_pos
  have hd : 0 < (w.den:ℝ) := by exact_mod_cast w.den_pos
  apply pos_of_mul_pos_right (a := (w.den:ℝ)*weightScale) _ (mul_pos hd hs).le
  linear_combination (norm := ring_nf) hp - ((s:ℝ)*w.den*weightScale)*he
  norm_num

/-- The exact [-1,1] Gauss–Legendre weights lie in the two consecutive
binary64 endpoints supplied to the sector evaluator. -/
theorem weight_mem (i : Fin 96) :
    (data[i.val]!.weightLo:ℝ) < weight i ∧ weight i < data[i.val]!.weightHi := by
  obtain ⟨lo,hi,ord⟩ := of_decide_eq_true (all_weights_checked i)
  have hlo := checked_difference_sign i _ _ lo
  have hhi := checked_difference_sign i _ _ hi
  push_cast at hhi
  have hord : (data[i.val]!.weightLo:ℝ) < data[i.val]!.weightHi := by exact_mod_cast ord
  let a : ℝ := orientation i*slopePolynomial (root i)
  change 0 < a*(weight i-_) at hlo
  have hu : 0 < a*((data[i.val]!.weightHi:ℝ)-weight i) := by
    dsimp only [a]; linarith only [hhi]
  rcases lt_trichotomy a 0 with ha|ha|ha
  · have := neg_of_mul_pos_right hlo ha.le
    have := neg_of_mul_pos_right hu ha.le
    linarith
  · simp [ha] at hlo
  · exact ⟨sub_pos.mp (pos_of_mul_pos_right hlo ha.le),
      sub_pos.mp (pos_of_mul_pos_right hu ha.le)⟩

private theorem positive_weight_lower : ∀ i : Fin 96, 0 < data[i.val]!.weightLo := by
  decide +kernel

theorem weight_pos (i : Fin 96) : 0 < weight i :=
  (show (0:ℝ) < data[i.val]!.weightLo by exact_mod_cast positive_weight_lower i).trans (weight_mem i).1

theorem quadrature_error (f : ℝ → ℂ) (hf : IntervalIntegrable f volume (-1) 1)
    (c : ℕ → ℂ) {δ : ℝ}
    (herr : ∀ x ∈ Icc (-1:ℝ) 1, ‖f x - ∑ k ∈ range 192, c k*(x:ℂ)^k‖ ≤ δ) :
    ‖(∫ x in (-1:ℝ)..1, f x) - ∑ i, (weight i:ℂ)*f (node i)‖ ≤ 4*δ :=
  quadrature_error_of_polynomial f hf c (fun i => (weight_pos i).le) herr

end SphericalLogEnergy.Gauss

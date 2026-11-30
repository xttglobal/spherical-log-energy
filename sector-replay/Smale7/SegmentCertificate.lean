/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale7.MeanValueCertificate
import Smale7.CheckedQuadratic

/-! Taylor and variation bounds along the actual centre-to-point segment.
The enclosing displacement radii need not define the evaluation domain. -/

namespace Smale7

open Set LeanCert.Core LeanCert.Engine

theorem higherDerivative_segment_variation (ds : List (Nat → ℝ))
    (p : ExpressionProgram) (next index : Nat) (v : Nat → ℝ)
    (radius bounds d : Parameters3) (hwell : wellFormed p next = true)
    (hdom : ∀ t ∈ Icc (0 : ℝ) 1, programDomain p next (parameterEnv v (t • d)))
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i : Fin 3,
      |higherDerivative (ds ++ [embed3 (basis3 i)])
        (fun w => runExpressions p next w index) (parameterEnv v (t • d))| ≤ bounds i)
    (hd : InBox3 radius d) :
    |higherDerivative ds (fun w => runExpressions p next w index) (parameterEnv v d) -
      higherDerivative ds (fun w => runExpressions p next w index) v| ≤
      bounds 0 * radius 0 + bounds 1 * radius 1 + bounds 2 * radius 2 := by
  let f := higherDerivative ds (fun w => runExpressions p next w index)
  have hdiff (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      DifferentiableAt ℝ (fun s => f (parameterEnv v (s • d))) t := by
    have h := differentiableAt_higherDerivative_affine ds p next v (embed3 d) t index hwell
      (by rw [affineEnv_embed3]; exact hdom t ht)
    simpa only [affineEnv_embed3] using h
  have hderiv (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      ‖deriv (fun s => f (parameterEnv v (s • d))) t‖ ≤
        bounds 0 * radius 0 + bounds 1 * radius 1 + bounds 2 * radius 2 := by
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, le_of_lt ht.2⟩
    let g : Parameters3 := fun i => higherDerivative (ds ++ [embed3 (basis3 i)])
      (fun w => runExpressions p next w index) (parameterEnv v (t • d))
    have hg (i : Fin 3) : |g i| ≤ bounds i := hbound t ht' i
    have hG (i : Fin 3) : 0 ≤ bounds i := le_trans (abs_nonneg _) (hg i)
    have hprod (i : Fin 3) : |g i * d i| ≤ bounds i * radius i := by
      rw [abs_mul]
      exact mul_le_mul (hg i) (hd i) (abs_nonneg _) (hG i)
    rw [show (fun s => f (parameterEnv v (s • d))) =
      (fun s => higherDerivative ds (fun w => runExpressions p next w index)
        (parameterEnv v (s • d))) from rfl,
      higherDerivative_parameter_line,
      higherDerivative_direction_linear ds p next index v _ d hwell (hdom t ht'), Real.norm_eq_abs]
    change |g 0 * d 0 + g 1 * d 1 + g 2 * d 2| ≤ _
    calc
      _ ≤ |g 0 * d 0 + g 1 * d 1| + |g 2 * d 2| := abs_add_le _ _
      _ ≤ (|g 0 * d 0| + |g 1 * d 1|) + |g 2 * d 2| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ _ := add_le_add (add_le_add (hprod 0) (hprod 1)) (hprod 2)
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht => (hdiff t ht).hasDerivAt.hasDerivWithinAt) hderiv
  simpa only [one_smul, zero_smul, parameterEnv_zero, Real.norm_eq_abs] using h

theorem program_segment_meanLower (p : ExpressionProgram) (next index : Nat) (v : Nat → ℝ)
    (radius bounds d : Parameters3) (hwell : wellFormed p next = true)
    (hdom : ∀ t ∈ Icc (0 : ℝ) 1, programDomain p next (parameterEnv v (t • d)))
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i : Fin 3,
      |directionalDerivative (embed3 (basis3 i))
        (fun w => runExpressions p next w index) (parameterEnv v (t • d))| ≤ bounds i)
    (hd : InBox3 radius d) :
    runExpressions p next v index -
        (bounds 0 * radius 0 + bounds 1 * radius 1 + bounds 2 * radius 2) ≤
      runExpressions p next (parameterEnv v d) index := by
  have h := higherDerivative_segment_variation [] p next index v radius bounds d hwell hdom hbound hd
  simpa only [higherDerivative, neg_le_sub_iff_le_add, sub_le_iff_le_add, add_comm] using (abs_le.mp h).1

theorem program_segment_quadraticLower (p : ExpressionProgram) (next index : Nat)
    (v : Nat → ℝ) (d : Parameters3) (A : Symmetric3 ℝ)
    (hdom : ∀ t ∈ Icc (0 : ℝ) 1, programDomain p next (parameterEnv v (t • d)))
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a b c,
      A.eval a b c ≤ (programHessian3 p next index v (t • d)).eval a b c) :
    runExpressions p next v index +
        programGradient3 p next index v 0 * d 0 +
        programGradient3 p next index v 1 * d 1 +
        programGradient3 p next index v 2 * d 2 + A.eval (d 0) (d 1) (d 2) / 2 ≤
      runExpressions p next (parameterEnv v d) index := by
  have hsource : programDomain p next v := by simpa using hdom 0 (by constructor <;> norm_num)
  have hsegment (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      programDomain p next (affineEnv v (embed3 d) t) := by
    rw [affineEnv_embed3]
    exact hdom t ht
  have hsecond (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      A.eval (d 0) (d 1) (d 2) ≤
        higherDerivative [embed3 d, embed3 d] (fun w => runExpressions p next w index)
          (affineEnv v (embed3 d) t) := by
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    rw [affineEnv_embed3, program_second_eq_hessian p next index v _ d (hdom t ht')]
    exact hH t ht' _ _ _
  have ht := program_quadraticLower p next v (embed3 d) index (A.eval (d 0) (d 1) (d 2))
    hsegment hsecond
  rw [program_first_eq_gradient p next index v d hsource, affineEnv_embed3] at ht
  simpa only [one_smul, ← add_assoc] using ht

/-- Exact supporting-plane witnesses certify the finite function on a whole
box once the matrix lower bound has been checked. -/
theorem program_segment_supportingLower (p : ExpressionProgram) (next index : Nat)
    (v : Nat → ℝ) (radius probe d : Parameters3) (A : Symmetric3 ℝ)
    (hdom : ∀ t ∈ Icc (0 : ℝ) 1, programDomain p next (parameterEnv v (t • d)))
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a b c,
      A.eval a b c ≤ (programHessian3 p next index v (t • d)).eval a b c)
    (hA : ∀ a b c, 0 ≤ A.eval a b c) (hd : InBox3 radius d) :
    runExpressions p next v index - A.eval (probe 0) (probe 1) (probe 2) / 2 -
        radius 0 * |programGradient3 p next index v 0 +
          A.xx * probe 0 + A.xy * probe 1 + A.xz * probe 2| -
        radius 1 * |programGradient3 p next index v 1 +
          A.xy * probe 0 + A.yy * probe 1 + A.yz * probe 2| -
        radius 2 * |programGradient3 p next index v 2 +
          A.xz * probe 0 + A.yz * probe 1 + A.zz * probe 2| ≤
      runExpressions p next (parameterEnv v d) index := by
  exact le_trans (A.supporting_plane_box hA (runExpressions p next v index)
    (programGradient3 p next index v 0) (programGradient3 p next index v 1)
    (programGradient3 p next index v 2) (radius 0) (radius 1) (radius 2)
    (probe 0) (probe 1) (probe 2) (d 0) (d 1) (d 2) (hd 0) (hd 1) (hd 2))
    (program_segment_quadraticLower p next index v d A hdom hH)

theorem checked_program_segment_supportingLower (p : ExpressionProgram) (next index : Nat)
    (v : Nat → ℝ) (radius probe : Fin 3 → ℚ) (A : Symmetric3 ℚ) (L : LDLWitness)
    (I : Symmetric3 IntervalDyadic) (s centre : ℚ) (gradient : Fin 3 → IntervalDyadic) (d : Parameters3)
    (hdom : ∀ t ∈ Icc (0 : ℝ) 1, programDomain p next (parameterEnv v (t • d)))
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, (programHessian3 p next index v (t • d)).Enclosed I)
    (hmatrix : checkLowerMatrix I A s = true) (hLDL : checkLDL A L = true)
    (hc : (centre : ℝ) ≤ runExpressions p next v index)
    (hg : ∀ i, programGradient3 p next index v i ∈ gradient i)
    (hr : ∀ i, 0 ≤ radius i)
    (hd : InBox3 (fun i => (radius i : ℝ)) d) :
    (supportingLower centre gradient radius probe A : ℝ) ≤
      runExpressions p next (parameterEnv v d) index := by
  exact le_trans (supportingLower_sound centre gradient radius probe A _ _ hc hg hr)
    (program_segment_supportingLower p next index v (fun i => (radius i : ℝ))
      (fun i => (probe i : ℝ)) d A.real hdom
      (fun x hx a b c => checkLowerMatrix_sound I A s hmatrix _ (hH x hx) a b c)
      (checkLDL_sound A L hLDL) hd)
theorem checked_program_segment_diagonalLower (p : ExpressionProgram) (next index : Nat)
    (v : Nat → ℝ) (radius lambda : Fin 3 → ℚ) (I : Symmetric3 IntervalDyadic)
    (s centre : ℚ) (gradient : Fin 3 → IntervalDyadic) (d : Parameters3)
    (hdom : ∀ t ∈ Icc (0 : ℝ) 1, programDomain p next (parameterEnv v (t • d)))
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, (programHessian3 p next index v (t • d)).Enclosed I)
    (hmatrix : checkLowerMatrix I (diagonalMatrix lambda) s = true)
    (hc : (centre : ℝ) ≤ runExpressions p next v index)
    (hg : ∀ i, programGradient3 p next index v i ∈ gradient i)
    (hd : InBox3 (fun i => (radius i : ℝ)) d) :
    (diagonalLower centre gradient radius lambda : ℝ) ≤
      runExpressions p next (parameterEnv v d) index := by
  have hgrad (i : Fin 3) : |programGradient3 p next index v i| ≤
      (intervalDeviation (gradient i) 0 : ℝ) := by
    simpa using intervalDeviation_sound (gradient i) 0 _ (hg i)
  have hb (i : Fin 3) := scalarQuadraticLower_sound (lambda i)
    (intervalDeviation (gradient i) 0) (radius i)
    (programGradient3 p next index v i) (d i) (hgrad i) (hd i)
  have hquad := program_segment_quadraticLower p next index v d
    (diagonalMatrix lambda).real hdom
    (fun x hx a b c => checkLowerMatrix_sound I (diagonalMatrix lambda) s hmatrix _ (hH x hx) a b c)
  dsimp [diagonalLower]
  push_cast
  dsimp [diagonalMatrix, Symmetric3.real, Symmetric3.eval] at hquad
  linarith [hb 0, hb 1, hb 2]

#print axioms higherDerivative_segment_variation
#print axioms program_segment_quadraticLower
#print axioms checked_program_segment_supportingLower
#print axioms checked_program_segment_diagonalLower

end Smale7

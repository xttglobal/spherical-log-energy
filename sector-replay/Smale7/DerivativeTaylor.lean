/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale7.ProgramSmoothness
import Mathlib.Analysis.Calculus.Taylor

namespace Smale7

open Set
open LeanCert.Core LeanCert.Engine
open scoped Topology

theorem affineEnv_add (v d : Nat → ℝ) (s t : ℝ) :
    affineEnv (affineEnv v d t) d s = affineEnv v d (t + s) := by
  funext i
  simp only [affineEnv]
  ring

theorem directionalDerivative_affine (f : (Nat → ℝ) → ℝ)
    (v d : Nat → ℝ) (t : ℝ) :
    directionalDerivative d f (affineEnv v d t) =
      deriv (fun s => f (affineEnv v d s)) t := by
  simp only [directionalDerivative, affineEnv_add]
  simpa using deriv_comp_const_add (fun s => f (affineEnv v d s)) t 0

theorem higherDerivative_replicate (order : Nat) (f : (Nat → ℝ) → ℝ)
    (v d : Nat → ℝ) (t : ℝ) :
    higherDerivative (List.replicate order d) f (affineEnv v d t) =
      iteratedDeriv order (fun s => f (affineEnv v d s)) t := by
  induction order generalizing f with
  | zero => rfl
  | succ order ih =>
      simp only [List.replicate_succ, higherDerivative]
      rw [ih]
      simp only [directionalDerivative_affine, iteratedDeriv_succ']

/-- A second-derivative lower bound controls the actual function on an
entire segment, including its endpoints. -/
theorem quadraticLower_of_secondDerivative (f : ℝ → ℝ) (a b lower : ℝ)
    (hsmooth : ∀ x ∈ uIcc a b, ContDiffAt ℝ 2 f x)
    (hsecond : ∀ x ∈ uIoo a b, lower ≤ deriv (deriv f) x) :
    f a + deriv f a * (b - a) + lower * (b - a) ^ 2 / 2 ≤ f b := by
  by_cases hab : a = b
  · subst b
    simp
  have hf : ContDiffOn ℝ 2 f (uIcc a b) :=
    fun x hx => (hsmooth x hx).contDiffWithinAt
  obtain ⟨c, hc, heq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hab hf
  have hu : UniqueDiffOn ℝ (uIcc a b) := uniqueDiffOn_Icc (by grind)
  have hda : DifferentiableAt ℝ f a := (hsmooth a left_mem_uIcc).differentiableAt (by norm_num)
  have hwithin := hda.derivWithin (hu a left_mem_uIcc)
  norm_num [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_one,
    hwithin, iteratedDeriv_succ, iteratedDeriv_zero] at heq
  have hmul := mul_nonneg (sub_nonneg.mpr (hsecond c hc)) (sq_nonneg (b - a))
  nlinarith

theorem program_quadraticLower (p : ExpressionProgram) (next : Nat)
    (v d : Nat → ℝ) (index : Nat) (lower : ℝ)
    (hdom : ∀ t ∈ Icc (0 : ℝ) 1, programDomain p next (affineEnv v d t))
    (hsecond : ∀ t ∈ Ioo (0 : ℝ) 1,
      lower ≤ higherDerivative [d, d] (fun w => runExpressions p next w index)
        (affineEnv v d t)) :
    runExpressions p next v index +
        directionalDerivative d (fun w => runExpressions p next w index) v + lower / 2 ≤
      runExpressions p next (affineEnv v d 1) index := by
  let f : ℝ → ℝ := fun t => runExpressions p next (affineEnv v d t) index
  have hsmooth : ∀ t ∈ uIcc (0 : ℝ) 1, ContDiffAt ℝ 2 f t := by
    intro t ht
    apply runExpressions_contDiffAt p next 2 (affineEnv v d) t ?_ ?_ index
    · intro i
      exact contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const)
    · apply hdom t
      simpa using ht
  have hbound : ∀ t ∈ uIoo (0 : ℝ) 1, lower ≤ deriv (deriv f) t := by
    intro t ht
    have h := hsecond t (by simpa using ht)
    have hd := higherDerivative_replicate 2 (fun w => runExpressions p next w index) v d t
    have hd' : higherDerivative [d, d] (fun w => runExpressions p next w index)
        (affineEnv v d t) = deriv (deriv f) t := by
      simpa [List.replicate_succ, iteratedDeriv_succ, iteratedDeriv_zero, f] using hd
    exact hd' ▸ h
  have h := quadraticLower_of_secondDerivative f 0 1 lower hsmooth hbound
  simpa [f, directionalDerivative] using h

/-- Interval evaluation supplies the real domain and second-derivative
bound used by Taylor's theorem. No differentiability premise is imported. -/
theorem checked_program_quadraticLower (cfg : DyadicConfig) (hprec : cfg.precision ≤ 0)
    (p : ExpressionProgram) (next : Nat) (input output : Array IntervalDyadic)
    (v d : Nat → ℝ) (index : Nat) (lower : ℚ)
    (hwell : wellFormed p next = true)
    (hsize : input.size = repeatedInputCount 2 next)
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1,
      envMemDyadic (jetInput [d, d] (affineEnv v d t)) (arrayEnv input))
    (hcheck : runExpressionArray cfg (repeatedDual 2 p) input = some output)
    (hlower : lower ≤ (arrayEnv output (repeatedOutputIndex 2 index)).lo.toRat) :
    runExpressions p next v index +
        directionalDerivative d (fun w => runExpressions p next w index) v + (lower : ℝ) / 2 ≤
      runExpressions p next (affineEnv v d 1) index := by
  have hpoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      programDomain p next (affineEnv v d t) ∧
        (lower : ℝ) ≤ higherDerivative [d, d] (fun w => runExpressions p next w index)
          (affineEnv v d t) := by
    have hr := runExpressionArray_correct cfg hprec (repeatedDual 2 p)
      (jetInput [d, d] (affineEnv v d t)) input output (hmem t ht) hcheck
    rw [hsize] at hr
    have hd := higherDerivative_correct 2 [d, d] p next (affineEnv v d t) index
      rfl hwell hr.2
    refine ⟨hd.1, ?_⟩
    rw [hd.2]
    exact le_trans (by exact_mod_cast hlower) (hr.1 (repeatedOutputIndex 2 index)).1
  exact program_quadraticLower p next v d index lower
    (fun t ht => (hpoint t ht).1)
    (fun t ht => (hpoint t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).2)

#print axioms higherDerivative_replicate
#print axioms quadraticLower_of_secondDerivative
#print axioms program_quadraticLower
#print axioms checked_program_quadraticLower

end Smale7

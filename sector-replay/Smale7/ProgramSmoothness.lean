/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale7.HigherDerivatives

/-! Existence of the mixed derivatives used by mean-value and Taylor bounds. -/

namespace Smale7

open scoped Topology

theorem Expression.contDiffAt_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : Expression) (order : WithTop ℕ∞) (env : E → Nat → ℝ) (x : E)
    (hin : ∀ i, ContDiffAt ℝ order (fun y => env y i) x) (hdom : e.domain (env x)) :
    ContDiffAt ℝ order (fun y => e.eval (env y)) x := by
  induction e with
  | constant _ => exact contDiffAt_const
  | var i => exact hin i
  | add a b ha hb => exact (ha hdom.1).add (hb hdom.2)
  | mul a b ha hb => exact (ha hdom.1).mul (hb hdom.2)
  | neg a ha => exact (ha hdom).neg
  | inv a ha => exact (ha hdom.1).inv hdom.2
  | sin a ha => exact (ha hdom).sin
  | cos a ha => exact (ha hdom).cos
  | log a ha => exact (ha hdom.1).log hdom.2

theorem runExpressions_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ExpressionProgram) (next : Nat) (order : WithTop ℕ∞) (env : E → Nat → ℝ) (x : E)
    (hin : ∀ i, ContDiffAt ℝ order (fun y => env y i) x)
    (hdom : programDomain p next (env x)) (index : Nat) :
    ContDiffAt ℝ order (fun y => runExpressions p next (env y) index) x := by
  induction p generalizing next env with
  | nil => exact hin index
  | cons e rest ih =>
      apply ih (next + 1) (fun y => Function.update (env y) next (e.eval (env y))) ?_ hdom.2
      intro i
      by_cases hi : i = next
      · subst i
        simpa only [Function.update_self] using e.contDiffAt_eval order env x hin hdom.1
      · simpa only [Function.update_of_ne hi] using hin i

theorem Expression.domain_derivativeExpr (e : Expression) (v d : Nat → ℝ)
    (hdom : e.domain v) : e.derivativeExpr.domain (interleave v d) := by
  induction e <;> simp_all [Expression.derivativeExpr, Expression.domain]

theorem Expression.domain_update_of_varsLT (e : Expression) (bound : Nat)
    (v : Nat → ℝ) (value : ℝ) (hwell : e.varsLT bound = true) :
    e.domain (Function.update v bound value) ↔ e.domain v := by
  induction e with
  | constant _ => rfl
  | var _ => rfl
  | add a b ha hb =>
      simp only [Expression.varsLT, Bool.and_eq_true] at hwell
      simp only [Expression.domain, ha hwell.1, hb hwell.2]
  | mul a b ha hb =>
      simp only [Expression.varsLT, Bool.and_eq_true] at hwell
      simp only [Expression.domain, ha hwell.1, hb hwell.2]
  | neg a ha => exact ha hwell
  | sin a ha => exact ha hwell
  | cos a ha => exact ha hwell
  | inv a ha =>
      simp only [Expression.domain, ha hwell,
        a.eval_update_of_varsLT bound v value hwell]
  | log a ha =>
      simp only [Expression.domain, ha hwell,
        a.eval_update_of_varsLT bound v value hwell]

theorem programDomain_dual (p : ExpressionProgram) (next : Nat) (v d : Nat → ℝ)
    (hwell : wellFormed p next = true) (hdom : programDomain p next v) :
    programDomain (dualProgram p) (2 * next) (interleave v d) := by
  induction p generalizing next v d with
  | nil => trivial
  | cons e rest ih =>
      simp only [wellFormed, Bool.and_eq_true] at hwell
      simp only [dualProgram, List.flatMap_cons, List.cons_append, List.nil_append,
        programDomain, Expression.eval_valueExpr]
      refine ⟨(e.domain_valueExpr v d).mpr hdom.1, ?_, ?_⟩
      · rw [e.derivativeExpr.domain_update_of_varsLT (2 * next) (interleave v d)
          (e.eval v) (e.varsLT_derivativeExpr next hwell.1)]
        exact e.domain_derivativeExpr v d hdom.1
      · rw [e.derivativeExpr.eval_update_of_varsLT (2 * next) (interleave v d)
          (e.eval v) (e.varsLT_derivativeExpr next hwell.1), interleave_updates]
        have hn : 2 * next + 1 + 1 = 2 * (next + 1) := by omega
        rw [hn]
        exact ih (next + 1) _ _ hwell.2 hdom.2

theorem repeatedDual_wellFormed (order : Nat) (p : ExpressionProgram) (next : Nat)
    (hwell : wellFormed p next = true) :
    wellFormed (repeatedDual order p) (repeatedInputCount order next) = true := by
  induction order generalizing p next with
  | zero => exact hwell
  | succ order ih => exact ih (dualProgram p) (2 * next) (wellFormed_dualProgram p next hwell)

theorem repeatedDual_domain (order : Nat) (ds : List (Nat → ℝ))
    (p : ExpressionProgram) (next : Nat) (v : Nat → ℝ)
    (hlen : ds.length = order) (hwell : wellFormed p next = true)
    (hdom : programDomain p next v) :
    programDomain (repeatedDual order p) (repeatedInputCount order next) (jetInput ds v) := by
  induction order generalizing ds p next v with
  | zero =>
      cases ds with
      | nil => simpa only [repeatedDual, repeatedInputCount, jetInput] using hdom
      | cons d ds => simp at hlen
  | succ order ih =>
      cases ds with
      | nil => simp at hlen
      | cons d ds =>
          have hlen' : (ds.map liftDirection).length = order := by simpa using hlen
          have h := ih (ds.map liftDirection) (dualProgram p) (2 * next) (interleave v d)
            hlen' (wellFormed_dualProgram p next hwell) (programDomain_dual p next v d hwell hdom)
          simpa only [repeatedDual, repeatedInputCount, jetInput] using h

theorem higherDerivative_correct_of_domain (ds : List (Nat → ℝ))
    (p : ExpressionProgram) (next : Nat) (v : Nat → ℝ) (index : Nat)
    (hwell : wellFormed p next = true) (hdom : programDomain p next v) :
    higherDerivative ds (fun w => runExpressions p next w index) v =
      runExpressions (repeatedDual ds.length p) (repeatedInputCount ds.length next)
        (jetInput ds v) (repeatedOutputIndex ds.length index) :=
  (higherDerivative_correct ds.length ds p next v index rfl hwell
    (repeatedDual_domain ds.length ds p next v rfl hwell hdom)).2

def repeatedLift : Nat → (Nat → ℝ) → (Nat → ℝ)
  | 0, d => d
  | k + 1, d => repeatedLift k (liftDirection d)

theorem jetInput_affine (order : Nat) (ds : List (Nat → ℝ))
    (v e : Nat → ℝ) (t : ℝ) (hlen : ds.length = order) :
    jetInput ds (affineEnv v e t) = affineEnv (jetInput ds v) (repeatedLift order e) t := by
  induction order generalizing ds v e with
  | zero =>
      cases ds with
      | nil => simp only [jetInput, repeatedLift]
      | cons d ds => simp at hlen
  | succ order ih =>
      cases ds with
      | nil => simp at hlen
      | cons d ds =>
          have hlen' : (ds.map liftDirection).length = order := by simpa using hlen
          simp only [jetInput, repeatedLift]
          rw [← affineEnv_interleave]
          exact ih (ds.map liftDirection) (interleave v d) (liftDirection e) hlen'

/-- Every iterated mixed derivative is differentiable along every affine
parameter line wherever the original arithmetic program has valid domains. -/
theorem differentiableAt_higherDerivative_affine (ds : List (Nat → ℝ))
    (p : ExpressionProgram) (next : Nat) (v e : Nat → ℝ) (t : ℝ) (index : Nat)
    (hwell : wellFormed p next = true) (hdom : programDomain p next (affineEnv v e t)) :
    DifferentiableAt ℝ (fun s => higherDerivative ds
      (fun w => runExpressions p next w index) (affineEnv v e s)) t := by
  have hnear := programDomain_eventually p next (affineEnv v e) t
    (fun i => (affineEnv_hasDerivAt v e t i).continuousAt) hdom
  have heq : (fun s => higherDerivative ds (fun w => runExpressions p next w index)
      (affineEnv v e s)) =ᶠ[𝓝 t]
      (fun s => runExpressions (repeatedDual ds.length p) (repeatedInputCount ds.length next)
        (affineEnv (jetInput ds v) (repeatedLift ds.length e) s)
        (repeatedOutputIndex ds.length index)) := by
    filter_upwards [hnear] with s hs
    rw [higherDerivative_correct_of_domain ds p next (affineEnv v e s) index hwell hs,
      jetInput_affine ds.length ds v e s rfl]
  have hdeep := repeatedDual_domain ds.length ds p next (affineEnv v e t) rfl hwell hdom
  rw [jetInput_affine ds.length ds v e t rfl] at hdeep
  have hd := runDual_hasDerivAt (repeatedDual ds.length p) (repeatedInputCount ds.length next)
    (affineEnv (jetInput ds v) (repeatedLift ds.length e)) (repeatedLift ds.length e) t
    (affineEnv_hasDerivAt (jetInput ds v) (repeatedLift ds.length e) t) hdeep
    (repeatedOutputIndex ds.length index)
  exact (hd.congr_of_eventuallyEq heq).differentiableAt

#print axioms programDomain_dual
#print axioms runExpressions_contDiffAt
#print axioms differentiableAt_higherDerivative_affine

end Smale7

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale7.Differentiation
import Smale7.IntervalProgram

/-! Forward differentiation of entire straight-line programs. -/

namespace Smale7

open LeanCert.Core

def Instruction.toExpression : Instruction → Expression
  | .constant q => .constant q
  | .copy i => .var i
  | .add i j => .add (.var i) (.var j)
  | .mul i j => .mul (.var i) (.var j)
  | .neg i => .neg (.var i)
  | .inv i => .inv (.var i)
  | .sin i => .sin (.var i)
  | .cos i => .cos (.var i)
  | .log i => .log (.var i)

theorem Instruction.eval_toExpression (s : Instruction) (env : Nat → ℝ) :
    s.toExpression.eval env = Expr.eval env s.expr := by
  cases s <;> rfl

abbrev ExpressionProgram := List Expression

noncomputable def runExpressions : ExpressionProgram → Nat → (Nat → ℝ) → (Nat → ℝ)
  | [], _, env => env
  | e :: rest, next, env =>
      runExpressions rest (next + 1) (Function.update env next (e.eval env))

theorem runExpressions_of_instructions (p : Program) (next : Nat) (env : Nat → ℝ) :
    runExpressions (p.map Instruction.toExpression) next env = runReal p next env := by
  induction p generalizing next env with
  | nil => rfl
  | cons s rest ih =>
      simp only [List.map_cons, runExpressions, runReal, Instruction.eval_toExpression]
      exact ih _ _

noncomputable def programDomain : ExpressionProgram → Nat → (Nat → ℝ) → Prop
  | [], _, _ => True
  | e :: rest, next, env =>
      e.domain env ∧ programDomain rest (next + 1) (Function.update env next (e.eval env))

noncomputable def runDual : ExpressionProgram → Nat → (Nat → ℝ) → (Nat → ℝ) →
    ((Nat → ℝ) × (Nat → ℝ))
  | [], _, values, derivatives => (values, derivatives)
  | e :: rest, next, values, derivatives =>
      runDual rest (next + 1)
        (Function.update values next (e.eval values))
        (Function.update derivatives next
          (e.derivativeExpr.eval (interleave values derivatives)))

theorem runDual_value (p : ExpressionProgram) (next : Nat) (v d : Nat → ℝ) :
    (runDual p next v d).1 = runExpressions p next v := by
  induction p generalizing next v d with
  | nil => rfl
  | cons e rest ih =>
      simp only [runDual, runExpressions]
      exact ih _ _ _

/-- The formal chain rule applies to every register of the complete program. -/
theorem runDual_hasDerivAt (p : ExpressionProgram) (next : Nat)
    (env : ℝ → Nat → ℝ) (derivatives : Nat → ℝ) (t : ℝ)
    (hinputs : ∀ i, HasDerivAt (fun s => env s i) (derivatives i) t)
    (hdom : programDomain p next (env t)) (output : Nat) :
    HasDerivAt (fun s => runExpressions p next (env s) output)
      ((runDual p next (env t) derivatives).2 output) t := by
  induction p generalizing next env derivatives with
  | nil => exact hinputs output
  | cons e rest ih =>
      simp only [programDomain] at hdom
      simp only [runExpressions, runDual]
      apply ih (next + 1) (fun s => Function.update (env s) next (e.eval (env s)))
        (Function.update derivatives next
          (e.derivativeExpr.eval (interleave (env t) derivatives))) ?_ hdom.2
      intro i
      by_cases hi : i = next
      · subst i
        simpa only [Function.update_self] using
          e.hasDerivAt_eval env derivatives t hinputs hdom.1
      · simpa only [Function.update_of_ne hi] using hinputs i

def Expression.varsLT (bound : Nat) : Expression → Bool
  | .constant _ => true
  | .var i => i < bound
  | .add a b => a.varsLT bound && b.varsLT bound
  | .mul a b => a.varsLT bound && b.varsLT bound
  | .neg a => a.varsLT bound
  | .inv a => a.varsLT bound
  | .sin a => a.varsLT bound
  | .cos a => a.varsLT bound
  | .log a => a.varsLT bound

def wellFormed : ExpressionProgram → Nat → Bool
  | [], _ => true
  | e :: rest, next => e.varsLT next && wellFormed rest (next + 1)

theorem Expression.eval_update_of_varsLT (e : Expression) (bound : Nat)
    (env : Nat → ℝ) (value : ℝ) (h : e.varsLT bound = true) :
    e.eval (Function.update env bound value) = e.eval env := by
  induction e with
  | constant q => rfl
  | var i =>
      have hi : i < bound := by simpa [Expression.varsLT] using h
      exact Function.update_of_ne (Nat.ne_of_lt hi) value env
  | _ => simp_all [Expression.varsLT, Expression.eval, Bool.and_eq_true]

theorem Expression.varsLT_rename (e : Expression) (n m : Nat) (f : Nat → Nat)
    (hf : ∀ i, i < n → f i < m) (h : e.varsLT n = true) :
    (e.rename f).varsLT m = true := by
  induction e with
  | var i =>
      have hi : i < n := by simpa [Expression.varsLT] using h
      simpa [Expression.rename, Expression.varsLT] using hf i hi
  | _ => simp_all [Expression.rename, Expression.varsLT, Bool.and_eq_true]

theorem Expression.varsLT_valueExpr (e : Expression) (n : Nat)
    (h : e.varsLT n = true) : e.valueExpr.varsLT (2 * n) = true := by
  exact e.varsLT_rename n (2 * n) (2 * ·) (by intro i hi; omega) h

theorem Expression.varsLT_mono (e : Expression) (n m : Nat) (hnm : n ≤ m)
    (h : e.varsLT n = true) : e.varsLT m = true := by
  induction e with
  | var i =>
      have hi : i < n := by simpa [Expression.varsLT] using h
      simpa [Expression.varsLT] using Nat.lt_of_lt_of_le hi hnm
  | _ => simp_all [Expression.varsLT, Bool.and_eq_true]

theorem Expression.varsLT_derivativeExpr (e : Expression) (n : Nat)
    (h : e.varsLT n = true) : e.derivativeExpr.varsLT (2 * n) = true := by
  induction e with
  | constant q => rfl
  | var i =>
      have hi : i < n := by simpa [Expression.varsLT] using h
      simp only [Expression.derivativeExpr, Expression.varsLT, decide_eq_true_eq]
      omega
  | add a b ha hb =>
      simp only [Expression.varsLT, Bool.and_eq_true] at h
      simp [Expression.derivativeExpr, Expression.varsLT, ha h.1, hb h.2]
  | mul a b ha hb =>
      simp only [Expression.varsLT, Bool.and_eq_true] at h
      simp [Expression.derivativeExpr, Expression.varsLT, ha h.1, hb h.2,
        a.varsLT_valueExpr n h.1, b.varsLT_valueExpr n h.2]
  | neg a ha => exact ha h
  | inv a ha =>
      simp [Expression.derivativeExpr, Expression.varsLT, ha h, a.varsLT_valueExpr n h]
  | sin a ha =>
      simp [Expression.derivativeExpr, Expression.varsLT, ha h, a.varsLT_valueExpr n h]
  | cos a ha =>
      simp [Expression.derivativeExpr, Expression.varsLT, ha h, a.varsLT_valueExpr n h]
  | log a ha =>
      simp [Expression.derivativeExpr, Expression.varsLT, ha h, a.varsLT_valueExpr n h]

theorem interleave_updates (v d : Nat → ℝ) (n : Nat) (value derivative : ℝ) :
    Function.update (Function.update (interleave v d) (2 * n) value) (2 * n + 1) derivative =
      interleave (Function.update v n value) (Function.update d n derivative) := by
  funext i
  by_cases heven : i = 2 * n
  · subst i
    simp
  · by_cases hodd : i = 2 * n + 1
    · subst i
      simp
    · have hdiv : i / 2 ≠ n := by omega
      simp [interleave, Function.update_of_ne heven, Function.update_of_ne hodd,
        Function.update_of_ne hdiv]

def dualProgram (p : ExpressionProgram) : ExpressionProgram :=
  p.flatMap (fun e => [e.valueExpr, e.derivativeExpr])

theorem wellFormed_dualProgram (p : ExpressionProgram) (next : Nat)
    (hwell : wellFormed p next = true) :
    wellFormed (dualProgram p) (2 * next) = true := by
  induction p generalizing next with
  | nil => rfl
  | cons e rest ih =>
      simp only [wellFormed, Bool.and_eq_true] at hwell
      simp only [dualProgram, List.flatMap_cons, List.cons_append, List.nil_append,
        wellFormed, Bool.and_eq_true]
      refine ⟨e.varsLT_valueExpr next hwell.1, ?_, ?_⟩
      · exact e.derivativeExpr.varsLT_mono (2 * next) (2 * next + 1) (by omega)
          (e.varsLT_derivativeExpr next hwell.1)
      · have hnext : 2 * next + 1 + 1 = 2 * (next + 1) := by omega
        rw [hnext]
        exact ih (next + 1) hwell.2

/-- The executable differentiated circuit agrees with semantic forward AD.
The index condition rejects reads from registers not yet computed. -/
theorem dualProgram_correct (p : ExpressionProgram) (next : Nat) (v d : Nat → ℝ)
    (hwell : wellFormed p next = true) :
    runExpressions (dualProgram p) (2 * next) (interleave v d) =
      interleave (runDual p next v d).1 (runDual p next v d).2 := by
  induction p generalizing next v d with
  | nil => rfl
  | cons e rest ih =>
      simp only [wellFormed, Bool.and_eq_true] at hwell
      simp only [dualProgram, List.flatMap_cons, List.cons_append, List.nil_append,
        runExpressions, Expression.eval_valueExpr]
      rw [e.derivativeExpr.eval_update_of_varsLT (2 * next) (interleave v d)
        (e.eval v) (e.varsLT_derivativeExpr next hwell.1)]
      rw [interleave_updates]
      have hnext : 2 * next + 1 + 1 = 2 * (next + 1) := by omega
      rw [hnext]
      exact ih (next + 1) _ _ hwell.2

/-- End-to-end derivative statement, using the transformed arithmetic program. -/
theorem dualProgram_hasDerivAt (p : ExpressionProgram) (next : Nat)
    (env : ℝ → Nat → ℝ) (derivatives : Nat → ℝ) (t : ℝ)
    (hinputs : ∀ i, HasDerivAt (fun s => env s i) (derivatives i) t)
    (hdom : programDomain p next (env t)) (hwell : wellFormed p next = true)
    (output : Nat) :
    HasDerivAt (fun s => runExpressions p next (env s) output)
      (runExpressions (dualProgram p) (2 * next) (interleave (env t) derivatives)
        (2 * output + 1)) t := by
  rw [dualProgram_correct p next (env t) derivatives hwell, interleave_odd]
  exact runDual_hasDerivAt p next env derivatives t hinputs hdom output

theorem Expression.domain_rename (e : Expression) (f : Nat → Nat) (env : Nat → ℝ) :
    (e.rename f).domain env ↔ e.domain (fun i => env (f i)) := by
  induction e <;> simp_all [Expression.rename, Expression.domain, Expression.eval_rename]

@[simp] theorem Expression.domain_valueExpr (e : Expression) (v d : Nat → ℝ) :
    e.valueExpr.domain (interleave v d) ↔ e.domain v := by
  simp [Expression.valueExpr, Expression.domain_rename]

/-- A successful domain check of the differentiated program also validates
the original program. No analytic domain assumption needs to be imported. -/
theorem programDomain_of_dual (p : ExpressionProgram) (next : Nat) (v d : Nat → ℝ)
    (hwell : wellFormed p next = true)
    (hdom : programDomain (dualProgram p) (2 * next) (interleave v d)) :
    programDomain p next v := by
  induction p generalizing next v d with
  | nil => trivial
  | cons e rest ih =>
      simp only [wellFormed, Bool.and_eq_true] at hwell
      simp only [dualProgram, List.flatMap_cons, List.cons_append, List.nil_append,
        programDomain, Expression.eval_valueExpr] at hdom
      refine ⟨(e.domain_valueExpr v d).mp hdom.1, ?_⟩
      have hrest := hdom.2.2
      rw [e.derivativeExpr.eval_update_of_varsLT (2 * next) (interleave v d)
        (e.eval v) (e.varsLT_derivativeExpr next hwell.1), interleave_updates] at hrest
      have hnext : 2 * next + 1 + 1 = 2 * (next + 1) := by omega
      rw [hnext] at hrest
      exact ih (next + 1) _ _ hwell.2 hrest

#print axioms runDual_hasDerivAt
#print axioms dualProgram_correct
#print axioms dualProgram_hasDerivAt

end Smale7

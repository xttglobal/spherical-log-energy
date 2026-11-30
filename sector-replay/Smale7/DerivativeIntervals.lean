/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale7.DifferentiatedProgram
import Smale7.ArrayProgram
import Smale7.TightExpression

namespace Smale7

open LeanCert.Core LeanCert.Engine

theorem Expression.domain_of_valid (e : Expression) (cfg : DyadicConfig)
    (hprec : cfg.precision ≤ 0) (realEnv : Nat → ℝ) (intervalEnv : IntervalDyadicEnv)
    (hmem : envMemDyadic realEnv intervalEnv)
    (hvalid : evalDomainValidDyadic e.toExpr intervalEnv cfg) :
    e.domain realEnv := by
  induction e with
  | constant _ => trivial
  | var _ => trivial
  | add a b ha hb => exact ⟨ha hvalid.1, hb hvalid.2⟩
  | mul a b ha hb => exact ⟨ha hvalid.1, hb hvalid.2⟩
  | neg a ha => exact ha hvalid
  | sin a ha => exact ha hvalid
  | cos a ha => exact ha hvalid
  | inv a ha =>
      refine ⟨ha hvalid.1, ?_⟩
      have hv := evalIntervalDyadic_correct_withInv a.toExpr a.supported
        realEnv intervalEnv hmem cfg hprec hvalid.1
      simp only [IntervalDyadic.mem_def, ← Expression.eval_eq] at hv
      intro hz
      rw [hz] at hv
      rcases hvalid.2 with hlo | hhi
      · have hl : (0 : ℝ) < ((evalIntervalDyadic a.toExpr intervalEnv cfg).lo.toRat : ℝ) := by
          exact_mod_cast hlo
        linarith [hv.1]
      · have hh : ((evalIntervalDyadic a.toExpr intervalEnv cfg).hi.toRat : ℝ) < 0 := by
          exact_mod_cast hhi
        linarith [hv.2]
  | log a ha =>
      refine ⟨ha hvalid.1, ?_⟩
      have hv := evalIntervalDyadic_correct_withInv a.toExpr a.supported
        realEnv intervalEnv hmem cfg hprec hvalid.1
      simp only [IntervalDyadic.mem_def, ← Expression.eval_eq] at hv
      have hl : (0 : ℝ) < ((evalIntervalDyadic a.toExpr intervalEnv cfg).lo.toRat : ℝ) := by
        exact_mod_cast hvalid.2
      intro hz
      rw [hz] at hv
      linarith [hv.1]

def runExpressionArray (cfg : DyadicConfig) : ExpressionProgram →
    Array IntervalDyadic → Option (Array IntervalDyadic)
  | [], env => some env
  | e :: rest, env =>
      match e.evalChecked cfg (arrayEnv env) with
      | none => none
      | some value => runExpressionArray cfg rest (env.push value)

theorem runExpressionArray_correct (cfg : DyadicConfig) (hprec : cfg.precision ≤ 0)
    (p : ExpressionProgram) (realEnv : Nat → ℝ) (input output : Array IntervalDyadic)
    (hmem : envMemDyadic realEnv (arrayEnv input))
    (hcheck : runExpressionArray cfg p input = some output) :
    envMemDyadic (runExpressions p input.size realEnv) (arrayEnv output) ∧
      programDomain p input.size realEnv := by
  induction p generalizing realEnv input output with
  | nil =>
      simp only [runExpressionArray, Option.some.injEq] at hcheck
      subst output
      exact ⟨hmem, trivial⟩
  | cons e rest ih =>
      simp only [runExpressionArray] at hcheck
      cases heval : e.evalChecked cfg (arrayEnv input) with
      | none => simp [heval] at hcheck
      | some value =>
          simp only [heval] at hcheck
          have hvalue := e.evalChecked_correct cfg hprec realEnv (arrayEnv input) hmem value heval
          have hnext : envMemDyadic (Function.update realEnv input.size (e.eval realEnv))
              (arrayEnv (input.push value)) := by
            rw [arrayEnv_push]
            intro i
            by_cases hi : i = input.size
            · subst i
              simpa only [Function.update_self] using hvalue.2
            · simpa only [Function.update_of_ne hi] using hmem i
          have hrest := ih _ _ output hnext hcheck
          simp only [Array.size_push] at hrest
          exact ⟨hrest.1, hvalue.1, hrest.2⟩

/-- The complete numerical check supplies both valid domains and a bound on
the actual derivative of the original program, rather than on a formal jet. -/
theorem derivative_mem_of_check (cfg : DyadicConfig) (hprec : cfg.precision ≤ 0)
    (p : ExpressionProgram) (next : Nat) (input output : Array IntervalDyadic)
    (env : ℝ → Nat → ℝ) (derivatives : Nat → ℝ) (t : ℝ)
    (hinputs : ∀ i, HasDerivAt (fun s => env s i) (derivatives i) t)
    (hsize : input.size = 2 * next)
    (hmem : envMemDyadic (interleave (env t) derivatives) (arrayEnv input))
    (hwell : wellFormed p next = true)
    (hcheck : runExpressionArray cfg (dualProgram p) input = some output)
    (index : Nat) :
    deriv (fun s => runExpressions p next (env s) index) t ∈
      arrayEnv output (2 * index + 1) := by
  have hresult := runExpressionArray_correct cfg hprec (dualProgram p)
    (interleave (env t) derivatives) input output hmem hcheck
  rw [hsize] at hresult
  have hdom := programDomain_of_dual p next (env t) derivatives hwell hresult.2
  have hd := dualProgram_hasDerivAt p next env derivatives t hinputs hdom hwell index
  rw [hd.deriv]
  exact hresult.1 (2 * index + 1)

#print axioms Expression.domain_of_valid
#print axioms runExpressionArray_correct
#print axioms derivative_mem_of_check

end Smale7

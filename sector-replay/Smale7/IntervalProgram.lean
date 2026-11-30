/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanCert.Engine.IntervalEvalDyadic

/-!
An interval checker for straight-line programs. The sector action reuses
intermediate quantities many times; expanding it into an expression tree
would repeat those computations. No assertion about the sector inequality
is an assumption of the checker.
-/

namespace Smale7

open LeanCert.Core LeanCert.Engine

inductive Instruction where
  | constant (q : ℚ)
  | copy (i : Nat)
  | add (i j : Nat)
  | mul (i j : Nat)
  | neg (i : Nat)
  | inv (i : Nat)
  | sin (i : Nat)
  | cos (i : Nat)
  | log (i : Nat)
  deriving Repr

def Instruction.expr : Instruction → Expr
  | .constant q => .const q
  | .copy i => .var i
  | .add i j => .add (.var i) (.var j)
  | .mul i j => .mul (.var i) (.var j)
  | .neg i => .neg (.var i)
  | .inv i => .inv (.var i)
  | .sin i => .sin (.var i)
  | .cos i => .cos (.var i)
  | .log i => .log (.var i)

theorem Instruction.supported (s : Instruction) : ExprSupportedWithInv s.expr := by
  cases s <;> simp only [Instruction.expr]
  · exact .const _
  · exact .var _
  · exact .add (.var _) (.var _)
  · exact .mul (.var _) (.var _)
  · exact .neg (.var _)
  · exact .inv (.var _)
  · exact .sin (.var _)
  · exact .cos (.var _)
  · exact .log (.var _)

abbrev Program := List Instruction

noncomputable def runReal : Program → Nat → (Nat → ℝ) → (Nat → ℝ)
  | [], _, env => env
  | s :: rest, next, env =>
      runReal rest (next + 1) (Function.update env next (Expr.eval env s.expr))

def runIntervals (cfg : DyadicConfig) :
    Program → Nat → IntervalDyadicEnv → Option IntervalDyadicEnv
  | [], _, env => some env
  | s :: rest, next, env =>
      if checkDomainValidDyadic s.expr env cfg then
        runIntervals cfg rest (next + 1)
          (Function.update env next (evalIntervalDyadic s.expr env cfg))
      else none

theorem runIntervals_correct (cfg : DyadicConfig) (hprec : cfg.precision ≤ 0)
    (program : Program) (next : Nat) (realEnv : Nat → ℝ)
    (intervalEnv result : IntervalDyadicEnv)
    (hmem : envMemDyadic realEnv intervalEnv)
    (hcheck : runIntervals cfg program next intervalEnv = some result) :
    envMemDyadic (runReal program next realEnv) result := by
  induction program generalizing next realEnv intervalEnv result with
  | nil =>
      simp only [runIntervals, Option.some.injEq] at hcheck
      subst result
      exact hmem
  | cons s rest ih =>
      simp only [runIntervals] at hcheck
      split at hcheck
      · rename_i hvalid
        apply ih (next + 1) _ _ result ?_ hcheck
        intro i
        by_cases hi : i = next
        · subst i
          simp only [Function.update_self]
          exact evalIntervalDyadic_correct_withInv s.expr s.supported realEnv
            intervalEnv hmem cfg hprec
            (checkDomainValidDyadic_correct s.expr intervalEnv cfg hvalid)
        · simpa only [Function.update_of_ne hi] using hmem i
      · contradiction

def checkLower (cfg : DyadicConfig) (program : Program) (next output : Nat)
    (env : IntervalDyadicEnv) (lower : ℚ) : Bool :=
  match runIntervals cfg program next env with
  | none => false
  | some result => decide (lower ≤ (result output).lo.toRat)

theorem lower_of_check (cfg : DyadicConfig) (hprec : cfg.precision ≤ 0)
    (program : Program) (next output : Nat) (realEnv : Nat → ℝ)
    (intervalEnv : IntervalDyadicEnv) (lower : ℚ)
    (hmem : envMemDyadic realEnv intervalEnv)
    (hcheck : checkLower cfg program next output intervalEnv lower = true) :
    (lower : ℝ) ≤ runReal program next realEnv output := by
  unfold checkLower at hcheck
  cases hrun : runIntervals cfg program next intervalEnv with
  | none => simp only [hrun, Bool.false_eq_true] at hcheck
  | some result =>
      simp only [hrun, decide_eq_true_eq] at hcheck
      have hvalue := runIntervals_correct cfg hprec program next realEnv
        intervalEnv result hmem hrun output
      exact le_trans (by exact_mod_cast hcheck) hvalue.1

#print axioms runIntervals_correct
#print axioms lower_of_check

end Smale7

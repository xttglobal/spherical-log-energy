/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale7.IntervalProgram

namespace Smale7

open LeanCert.Core LeanCert.Engine

def arrayEnv (a : Array IntervalDyadic) : IntervalDyadicEnv :=
  fun i => a[i]?.getD default

theorem arrayEnv_push (a : Array IntervalDyadic) (v : IntervalDyadic) :
    arrayEnv (a.push v) = Function.update (arrayEnv a) a.size v := by
  funext i
  by_cases hi : i = a.size
  · subst i
    simp [arrayEnv]
  · simp [arrayEnv, Array.getElem?_push, hi]

def runArray (cfg : DyadicConfig) : Program → Array IntervalDyadic →
    Option (Array IntervalDyadic)
  | [], env => some env
  | s :: rest, env =>
      if checkDomainValidDyadic s.expr (arrayEnv env) cfg then
        runArray cfg rest (env.push (evalIntervalDyadic s.expr (arrayEnv env) cfg))
      else none

theorem runArray_correct (cfg : DyadicConfig) (program : Program)
    (input output : Array IntervalDyadic)
    (h : runArray cfg program input = some output) :
    runIntervals cfg program input.size (arrayEnv input) = some (arrayEnv output) := by
  induction program generalizing input output with
  | nil =>
      simp only [runArray, Option.some.injEq] at h
      subst output
      rfl
  | cons s rest ih =>
      simp only [runArray] at h
      simp only [runIntervals]
      split at h
      · rename_i hvalid
        simp only [hvalid, ↓reduceIte]
        have hh := ih _ output h
        simpa only [Array.size_push, arrayEnv_push] using hh
      · contradiction

def checkArrayLower (cfg : DyadicConfig) (program : Program)
    (output : Nat) (input : Array IntervalDyadic) (lower : ℚ) : Bool :=
  match runArray cfg program input with
  | none => false
  | some result => decide (lower ≤ (arrayEnv result output).lo.toRat)

theorem lower_of_array_check (cfg : DyadicConfig) (hprec : cfg.precision ≤ 0)
    (program : Program) (output : Nat) (realEnv : Nat → ℝ)
    (input : Array IntervalDyadic) (lower : ℚ)
    (hmem : envMemDyadic realEnv (arrayEnv input))
    (hcheck : checkArrayLower cfg program output input lower = true) :
    (lower : ℝ) ≤ runReal program input.size realEnv output := by
  unfold checkArrayLower at hcheck
  cases hrun : runArray cfg program input with
  | none => simp only [hrun, Bool.false_eq_true] at hcheck
  | some result =>
      simp only [hrun, decide_eq_true_eq] at hcheck
      have hvalue := runIntervals_correct cfg hprec program input.size realEnv
        (arrayEnv input) (arrayEnv result) hmem
        (runArray_correct cfg program input result hrun) output
      exact le_trans (by exact_mod_cast hcheck) hvalue.1

#print axioms lower_of_array_check

end Smale7

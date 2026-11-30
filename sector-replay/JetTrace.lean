/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale7.ArchivedLeafCertificate
import ProgramBlock

/-! A register witness for the archived interval evaluator, including its
domain checks. The table may be generated outside the kernel. The resulting
equality is an input to the archived value, gradient, and Taylor theorems. -/
namespace SectorJet
open Smale7 Smale7.C07 LeanCert.Core LeanCert.Engine

def same (a b : IntervalDyadic) : Bool := decide (a.lo = b.lo ∧ a.hi = b.hi)

theorem same_iff {a b : IntervalDyadic} : same a b = true ↔ a = b := by
  cases a
  cases b
  simp [same]

theorem checked_congr (e : Expression) (cfg : DyadicConfig) (n : ℕ)
    (u v : ℕ → IntervalDyadic) (h : e.varsLT n = true) (hu : ∀ i < n, u i = v i) :
    e.evalChecked cfg u = e.evalChecked cfg v := by
  induction e with
  | var k => simp only [Expression.varsLT, decide_eq_true_eq] at h
             simp only [Expression.evalChecked, hu k h]
  | _ => simp_all [Expression.varsLT, Expression.evalChecked, Bool.and_eq_true]

def gate (W : ℕ → IntervalDyadic) (i : ℕ) (e : Expression) : Bool :=
  match e.evalChecked evaluationConfig W with
  | some a => same a (W i)
  | none => false

theorem gate_ok (W : ℕ → IntervalDyadic) (i : ℕ) (e : Expression)
    (h : gate W i e = true) : e.evalChecked evaluationConfig W = some (W i) := by
  cases he : e.evalChecked evaluationConfig W with
  | none => simp [gate,he] at h
  | some v => exact congrArg some (same_iff.mp (by simpa [gate,he] using h))

def check (W : ℕ → IntervalDyadic) (i : ℕ) : ExpressionProgram → Bool
  | [] => true
  | e::p => gate W i e && check W (i+1) p

theorem check_append (W : ℕ → IntervalDyadic) (i : ℕ) (p q : ExpressionProgram) :
    check W i (p++q) = (check W i p && check W (i+p.length) q) := by
  induction p generalizing i with
  | nil => simp [check]
  | cons e p ih => simp [check, ih, Bool.and_assoc, Nat.add_comm, Nat.add_left_comm]

def agrees (W : ℕ → IntervalDyadic) (a : Array IntervalDyadic) : Prop :=
  ∀ i < a.size, arrayEnv a i = W i

theorem run_of_checked (W : ℕ → IntervalDyadic) (p : ExpressionProgram)
    (a : Array IntervalDyadic) (ha : agrees W a)
    (hw : wellFormed p a.size = true) (hc : check W a.size p = true) :
    ∃ out, runExpressionArray evaluationConfig p a = some out ∧
      out.size = a.size + p.length ∧ agrees W out := by
  induction p generalizing a with
  | nil => exact ⟨a,rfl,by simp,ha⟩
  | cons e p ih =>
    obtain ⟨he,hp⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hwe,hwp⟩ := Bool.and_eq_true_iff.mp hw
    have hg := (checked_congr e evaluationConfig _ _ _ hwe ha).trans (gate_ok W _ e he)
    let a' := a.push (W a.size)
    have ha' : agrees W a' := by
      intro i hi
      change arrayEnv (a.push _) i = _
      rw [arrayEnv_push]
      by_cases h : i = a.size
      · subst i
        simp
      · rw [Function.update_of_ne h]
        simp only [a', Array.size_push] at hi
        exact ha _ (by omega)
    obtain ⟨out,hr,hs,ho⟩ := ih a' ha' (by simpa only [a', Array.size_push] using hwp)
      (by simpa only [a', Array.size_push] using hp)
    refine ⟨out,?_,?_,ho⟩
    · simpa only [runExpressionArray,hg] using hr
    · simp only [a', Array.size_push, List.length_cons] at hs ⊢
      omega

def liftCode (order : ℕ) (p : Program) :=
  repeatedDual order (p.map Instruction.toExpression)

theorem expand_append (order : ℕ) (p q : ExpressionProgram) :
    repeatedDual order (p++q) = repeatedDual order p ++ repeatedDual order q := by
  induction order generalizing p q with
  | zero => rfl
  | succ k ih => simp only [repeatedDual,dualProgram,List.flatMap_append,ih]

theorem expanded_length (order : ℕ) (p : ExpressionProgram) :
    (repeatedDual order p).length = 2^order*p.length := by
  induction order generalizing p with
  | zero => simp [repeatedDual]
  | succ k ih =>
    rw [repeatedDual,ih]
    have h (q : ExpressionProgram) : (dualProgram q).length = 2*q.length := by
      induction q with
      | nil => rfl
      | cons e q hq =>
        change ([e.valueExpr,e.derivativeExpr] ++ dualProgram q).length = _
        simp [hq, Nat.mul_add, Nat.add_comm] <;> omega
    rw [h,pow_succ,Nat.mul_assoc]

def checkedBlock (W : ℕ → IntervalDyadic) (order : ℕ) {a b : ℕ}
    (p : ProgramBlock a b) := check W (2^order*a) (liftCode order p.code) = true

theorem join (W : ℕ → IntervalDyadic) (order : ℕ) {a b c : ℕ}
    (p : ProgramBlock a b) (q : ProgramBlock b c)
    (hp : checkedBlock W order p) (hq : checkedBlock W order q) :
    checkedBlock W order (p.append q) := by
  unfold checkedBlock liftCode at *
  simp only [ProgramBlock.append,List.map_append,expand_append,check_append,expanded_length,
    List.length_map,← Nat.mul_add,p.next_eq,hp,hq,Bool.and_true]

end SectorJet

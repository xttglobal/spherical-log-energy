/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FixedInterval
import Smale7.ArrayProgram
open SphericalLogEnergy.Sector Smale7 LeanCert.Core LeanCert.Engine

namespace FixedTrace
def scale : ℤ := 2^100
def cfg : DyadicConfig := {precision := -100, taylorDepth := 30}
private theorem scale_pos : 0 < scale := by decide

def asDyadic (a : FixedInterval) : IntervalDyadic :=
  let l : LeanCert.Core.Dyadic := ⟨a.lo,-100⟩
  let u : LeanCert.Core.Dyadic := ⟨a.hi,-100⟩
  if h : l.toRat ≤ u.toRat then ⟨l,u,h⟩ else default

private theorem toRat_fixed (m : ℤ) :
    (LeanCert.Core.Dyadic.mk m (-100)).toRat = (m:ℚ)/scale := by
  simp [LeanCert.Core.Dyadic.toRat,LeanCert.Core.Dyadic.pow2Nat,scale]

private theorem asDyadic_mem {a : FixedInterval} (ha : a.lo ≤ a.hi) {x : ℝ} :
    x ∈ asDyadic a ↔ FixedInterval.contains scale a x := by
  have hd : (0:ℝ) < scale := by exact_mod_cast scale_pos
  have h : (LeanCert.Core.Dyadic.mk a.lo (-100)).toRat ≤
      (LeanCert.Core.Dyadic.mk a.hi (-100)).toRat := by
    rw [toRat_fixed,toRat_fixed]
    exact div_le_div_of_nonneg_right (by exact_mod_cast ha) (by exact_mod_cast scale_pos.le)
  unfold asDyadic
  dsimp only
  rw [dif_pos h]
  simp only [IntervalDyadic.mem_def,toRat_fixed,FixedInterval.contains]
  push_cast
  rw [div_le_iff₀ hd,le_div_iff₀ hd]

def slowGate (W : ℕ → FixedInterval) (j : ℕ) (s : Instruction) : Bool :=
  let env := asDyadic ∘ W
  let r := evalIntervalDyadic s.expr env cfg
  checkDomainValidDyadic s.expr env cfg &&
    decide (r.lo = (env j).lo ∧ r.hi = (env j).hi)

def gate (W : ℕ → FixedInterval) (j : ℕ) (s : Instruction) : Bool :=
  match s with
  | .add k l => (W k).checksAdd (W l) (W j)
  | .mul k l => FixedInterval.checksMul scale (W k) (W l) (W j)
  | .neg k => (W k).checksNeg (W j)
  | .inv k => FixedInterval.checksInv scale (W k) (W j)
  | _ => slowGate W j s

private theorem slow_sound (W : ℕ → FixedInterval) (v : ℕ → ℝ)
    (hv : ∀ i, FixedInterval.contains scale (W i) (v i)) (j : ℕ) (s : Instruction)
    (h : slowGate W j s = true) : FixedInterval.contains scale (W j) (Expr.eval v s.expr) := by
  have ho (i : ℕ) : (W i).lo ≤ (W i).hi := by exact_mod_cast (hv i).1.trans (hv i).2
  have hm : envMemDyadic v (asDyadic ∘ W) := fun i => (asDyadic_mem (ho i)).mpr (hv i)
  obtain ⟨hdom,heq⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hl,hh⟩ := of_decide_eq_true heq
  have hx := evalIntervalDyadic_correct_withInv s.expr s.supported v _ hm cfg (by decide)
    (checkDomainValidDyadic_correct s.expr _ cfg hdom)
  rw [← asDyadic_mem (ho j),IntervalDyadic.mem_def]
  rwa [IntervalDyadic.mem_def,hl,hh] at hx

theorem gate_sound (W : ℕ → FixedInterval) (v : ℕ → ℝ)
    (hv : ∀ i, FixedInterval.contains scale (W i) (v i)) (j : ℕ) (s : Instruction)
    (h : gate W j s = true) : FixedInterval.contains scale (W j) (Expr.eval v s.expr) := by
  cases s with
  | add k l => exact FixedInterval.add_sound (hv k) (hv l) h
  | mul k l => exact FixedInterval.mul_sound scale_pos (hv k) (hv l) h
  | neg k => exact FixedInterval.neg_sound (hv k) h
  | inv k => exact FixedInterval.inv_sound scale_pos (hv k) h
  | _ => exact slow_sound W v hv j _ h

def check (W : ℕ → FixedInterval) (start : Nat) : Program → Bool
  | [] => true
  | s::rest => gate W start s && check W (start+1) rest

theorem check_append (W : ℕ → FixedInterval) (j : Nat) (a b : Program) :
    check W j (a++b) = (check W j a && check W (j+a.length) b) := by
  induction a generalizing j with
  | nil => simp [check]
  | cons s a ih => simp [check,ih,Bool.and_assoc,Nat.add_comm,Nat.add_left_comm]

theorem checked (W : ℕ → FixedInterval) (p : Program) (j : Nat) (v : Nat → ℝ)
   (hv : ∀ i, FixedInterval.contains scale (W i) (v i)) (h : check W j p = true) :
   ∀ i, FixedInterval.contains scale (W i) (runReal p j v i) := by
  induction p generalizing j v with
  | nil => exact hv
  | cons s p ih =>
    obtain ⟨hg,ht⟩ := Bool.and_eq_true_iff.mp h
    apply ih (j+1) _ ?_ ht
    intro i
    by_cases he : i = j
    · subst i
      rw [Function.update_self]
      exact gate_sound W v hv j s hg
    · simpa only [Function.update_of_ne he] using hv i

end FixedTrace

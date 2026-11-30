/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale7.Differentiation
import Smale7.TightTrig

namespace Smale7

open LeanCert.Core LeanCert.Engine

/-- Evaluate an expression and check every singular operand using the same
intervals that enter the arithmetic. Trigonometric nodes use endpoint bounds. -/
def Expression.evalChecked (cfg : DyadicConfig) (env : IntervalDyadicEnv) :
    Expression → Option IntervalDyadic
  | .constant q => some (IntervalDyadic.ofIntervalRat (IntervalRat.singleton q) cfg.precision)
  | .var i => some (env i)
  | .add a b => do
      let x ← a.evalChecked cfg env
      let y ← b.evalChecked cfg env
      return (IntervalDyadic.add x y).roundOut cfg.precision
  | .mul a b => do
      let x ← a.evalChecked cfg env
      let y ← b.evalChecked cfg env
      return (IntervalDyadic.mul x y).roundOut cfg.precision
  | .neg a => do
      let x ← a.evalChecked cfg env
      return IntervalDyadic.neg x
  | .sin a => do
      let x ← a.evalChecked cfg env
      return sinEndpointsDyadic x cfg
  | .cos a => do
      let x ← a.evalChecked cfg env
      return cosEndpointsDyadic x cfg
  | .inv a => do
      let x ← a.evalChecked cfg env
      if 0 < x.lo.toRat ∨ x.hi.toRat < 0 then some (invIntervalDyadic x cfg) else none
  | .log a => do
      let x ← a.evalChecked cfg env
      if 0 < x.lo.toRat then some (logIntervalDyadic x cfg) else none

theorem nonzero_of_interval (I : IntervalDyadic) (x : ℝ) (hx : x ∈ I)
    (hvalid : 0 < I.lo.toRat ∨ I.hi.toRat < 0) : x ≠ 0 := by
  rcases hvalid with hlo | hhi
  · have h : (0 : ℝ) < (I.lo.toRat : ℝ) := by exact_mod_cast hlo
    linarith [hx.1]
  · have h : (I.hi.toRat : ℝ) < 0 := by exact_mod_cast hhi
    linarith [hx.2]

theorem Expression.evalChecked_correct (e : Expression) (cfg : DyadicConfig)
    (hprec : cfg.precision ≤ 0) (v : Nat → ℝ) (env : IntervalDyadicEnv)
    (hmem : envMemDyadic v env) (result : IntervalDyadic)
    (hcheck : e.evalChecked cfg env = some result) :
    e.domain v ∧ e.eval v ∈ result := by
  induction e generalizing result with
  | constant q =>
      simp only [Expression.evalChecked, Option.some.injEq] at hcheck
      subst result
      exact ⟨trivial, IntervalDyadic.mem_ofIntervalRat (IntervalRat.mem_singleton q) cfg.precision hprec⟩
  | var i =>
      simp only [Expression.evalChecked, Option.some.injEq] at hcheck
      subst result
      exact ⟨trivial, hmem i⟩
  | add a b ha hb =>
      cases hca : a.evalChecked cfg env with
      | none => simp [Expression.evalChecked, hca] at hcheck
      | some x =>
          cases hcb : b.evalChecked cfg env with
          | none => simp [Expression.evalChecked, hca, hcb] at hcheck
          | some y =>
              simp [Expression.evalChecked, hca, hcb] at hcheck
              subst result
              exact ⟨⟨(ha x hca).1, (hb y hcb).1⟩,
                IntervalDyadic.roundOut_contains (IntervalDyadic.mem_add (ha x hca).2 (hb y hcb).2) cfg.precision⟩
  | mul a b ha hb =>
      cases hca : a.evalChecked cfg env with
      | none => simp [Expression.evalChecked, hca] at hcheck
      | some x =>
          cases hcb : b.evalChecked cfg env with
          | none => simp [Expression.evalChecked, hca, hcb] at hcheck
          | some y =>
              simp [Expression.evalChecked, hca, hcb] at hcheck
              subst result
              exact ⟨⟨(ha x hca).1, (hb y hcb).1⟩,
                IntervalDyadic.roundOut_contains (IntervalDyadic.mem_mul (ha x hca).2 (hb y hcb).2) cfg.precision⟩
  | neg a ha =>
      cases hca : a.evalChecked cfg env with
      | none => simp [Expression.evalChecked, hca] at hcheck
      | some x =>
          simp [Expression.evalChecked, hca] at hcheck
          subst result
          exact ⟨(ha x hca).1, IntervalDyadic.mem_neg (ha x hca).2⟩
  | sin a ha =>
      cases hca : a.evalChecked cfg env with
      | none => simp [Expression.evalChecked, hca] at hcheck
      | some x =>
          simp [Expression.evalChecked, hca] at hcheck
          subst result
          exact ⟨(ha x hca).1, sinEndpointsDyadic_mem x cfg hprec _ (ha x hca).2⟩
  | cos a ha =>
      cases hca : a.evalChecked cfg env with
      | none => simp [Expression.evalChecked, hca] at hcheck
      | some x =>
          simp [Expression.evalChecked, hca] at hcheck
          subst result
          exact ⟨(ha x hca).1, cosEndpointsDyadic_mem x cfg hprec _ (ha x hca).2⟩
  | inv a ha =>
      cases hca : a.evalChecked cfg env with
      | none => simp [Expression.evalChecked, hca] at hcheck
      | some x =>
          simp only [Expression.evalChecked, hca, bind, Option.bind] at hcheck
          split at hcheck
          · rename_i hvalid
            simp only [Option.some.injEq] at hcheck
            subst result
            have hsub := ha x hca
            refine ⟨⟨hsub.1, nonzero_of_interval x _ hsub.2 hvalid⟩, ?_⟩
            exact evalIntervalDyadic_correct_withInv (.inv (.var 0)) (.inv (.var 0))
              (fun _ => a.eval v) (fun _ => x) (fun _ => hsub.2) cfg hprec ⟨trivial, hvalid⟩
          · contradiction
  | log a ha =>
      cases hca : a.evalChecked cfg env with
      | none => simp [Expression.evalChecked, hca] at hcheck
      | some x =>
          simp only [Expression.evalChecked, hca, bind, Option.bind] at hcheck
          split at hcheck
          · rename_i hvalid
            simp only [Option.some.injEq] at hcheck
            subst result
            have hsub := ha x hca
            refine ⟨⟨hsub.1, nonzero_of_interval x _ hsub.2 (Or.inl hvalid)⟩, ?_⟩
            exact evalIntervalDyadic_correct_withInv (.log (.var 0)) (.log (.var 0))
              (fun _ => a.eval v) (fun _ => x) (fun _ => hsub.2) cfg hprec ⟨trivial, hvalid⟩
          · contradiction

#print axioms Expression.evalChecked_correct

end Smale7

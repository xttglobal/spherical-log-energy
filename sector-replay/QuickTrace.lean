/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FastPhysical
import Smale7.TightExpression

namespace Smale7.Fast.Quick
open SphericalLogEnergy SphericalLogEnergy.Sector Smale7.C07 LeafTrace FixedTrace
open LeanCert.Core LeanCert.Engine

def cfg : DyadicConfig := {precision := -48,taylorDepth := 10}

def dy (b : LeafTrace.Box) : IntervalDyadic :=
  ⟨⟨b.bounds.lo,-100⟩,⟨b.bounds.hi,-100⟩,by
    simp [LeanCert.Core.Dyadic.toRat,LeanCert.Core.Dyadic.pow2Nat]
    exact div_le_div_of_nonneg_right (by exact_mod_cast b.ordered) (by norm_num)⟩

private theorem mem_dy {b : LeafTrace.Box} {x : ℝ}
    (hm : FixedInterval.contains scale b.bounds x) : x ∈ dy b := by
  have hd : 0 < (scale:ℝ) := by norm_num [scale]
  change ((LeanCert.Core.Dyadic.mk b.bounds.lo (-100)).toRat:ℝ) ≤ x ∧ x ≤ ((LeanCert.Core.Dyadic.mk b.bounds.hi (-100)).toRat:ℝ)
  simpa [LeanCert.Core.Dyadic.toRat,LeanCert.Core.Dyadic.pow2Nat,scale] using And.intro ((div_le_iff₀ hd).mpr hm.1) ((le_div_iff₀ hd).mpr hm.2)

def slow (B : ℕ → LeafTrace.Box) (j : ℕ) (s : Instruction) : Bool :=
  match s.toExpression.evalChecked cfg (dy ∘ B) with
  | none => false
  | some r => encloses (endpoints (B j)) ⟨r.lo.toRat,r.hi.toRat⟩

def gate (B : ℕ → LeafTrace.Box) (j : ℕ) (s : Instruction) : Bool :=
  let W (k : ℕ) := (B k).bounds
  match s with
  | .add a b => (W a).checksAdd (W b) (W j)
  | .mul a b => FixedInterval.checksMul scale (W a) (W b) (W j)
  | .neg a => (W a).checksNeg (W j)
  | .inv a => decide (0 < (W a).lo ∨ (W a).hi < 0) && FixedInterval.checksInv scale (W a) (W j)
  | _ => slow B j s

private theorem slow_ok (B : ℕ → LeafTrace.Box) (v : ℕ → ℝ)
    (hv : ∀ i, FixedInterval.contains scale (B i).bounds (v i)) (j : ℕ) (s : Instruction)
    (hc : slow B j s = true) :
    s.toExpression.domain v ∧ FixedInterval.contains scale (B j).bounds (s.toExpression.eval v) := by
  unfold slow at hc
  split at hc
  · contradiction
  next r hr =>
    have he := s.toExpression.evalChecked_correct cfg (by decide) v (dy ∘ B)
      (fun k => mem_dy (hv k)) r hr
    exact ⟨he.1,fixed_mem (enlarge hc he.2)⟩

private theorem gate_ok (B : ℕ → LeafTrace.Box) (v : ℕ → ℝ)
    (hv : ∀ i, FixedInterval.contains scale (B i).bounds (v i)) (j : ℕ) (s : Instruction)
    (hc : gate B j s = true) :
    s.toExpression.domain v ∧ FixedInterval.contains scale (B j).bounds (s.toExpression.eval v) := by
  cases s with
  | add a b => exact ⟨⟨trivial,trivial⟩,FixedInterval.add_sound (hv a) (hv b) hc⟩
  | mul a b => exact ⟨⟨trivial,trivial⟩,FixedInterval.mul_sound (by decide) (hv a) (hv b) hc⟩
  | neg a => exact ⟨trivial,FixedInterval.neg_sound (hv a) hc⟩
  | inv a =>
    obtain ⟨hd,hi⟩ := Bool.and_eq_true_iff.mp hc
    refine ⟨⟨trivial,?_⟩,FixedInterval.inv_sound (by decide) (hv a) hi⟩
    change v a ≠ 0
    intro hz
    have hm := hv a
    rcases of_decide_eq_true hd with hl|hh
    · have he : 0 < ((B a).bounds.lo:ℝ) := by exact_mod_cast hl
      simpa [hz] using he.trans_le hm.1
    · have he : ((B a).bounds.hi:ℝ) < 0 := by exact_mod_cast hh
      simpa [hz] using hm.2.trans_lt he
  | _ => exact slow_ok B v hv j _ hc

private theorem agree (s : Instruction) (u v : ℕ → ℝ) (j : ℕ)
    (h : s.toExpression.varsLT j = true) (ha : ∀ i, i<j → u i = v i) :
    s.toExpression.eval u = s.toExpression.eval v ∧ (s.toExpression.domain u ↔ s.toExpression.domain v) := by
  cases s <;> simp_all [Instruction.toExpression,Expression.varsLT,Expression.eval,Expression.domain,Bool.and_eq_true]

def check (B : ℕ → LeafTrace.Box) (start : Nat) : Program → Bool
  | [] => true
  | s::p => gate B start s && check B (start+1) p

/-- Both the real domain of the archived instructions and every computed
register enclosure hold for the original input environment. -/
theorem sound (B : ℕ → LeafTrace.Box) (p : Program) (j : Nat) (v : Nat → ℝ)
    (hv : ∀ i, i<j → FixedInterval.contains scale (B i).bounds (v i))
    (hw : wellFormed (p.map Instruction.toExpression) j = true) (hc : check B j p = true) :
    programDomain (p.map Instruction.toExpression) j v ∧
    ∀ i, i < j+p.length → FixedInterval.contains scale (B i).bounds (runReal p j v i) := by
  induction p generalizing j v with
  | nil => simpa [programDomain,runReal] using hv
  | cons s p ih =>
    obtain ⟨hg,ht⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hw₁,hw₂⟩ := Bool.and_eq_true_iff.mp hw
    let u (i : ℕ) := if i<j then v i else ((B i).bounds.lo:ℝ)/scale
    have hu (i : ℕ) : FixedInterval.contains scale (B i).bounds (u i) := by
      by_cases h : i<j
      · simpa [u,h] using hv i h
      · have hd : 0 < (scale:ℝ) := by norm_num [scale]
        simp only [u,if_neg h,FixedInterval.contains,div_mul_cancel₀ _ hd.ne',le_refl,true_and]
        exact_mod_cast (B i).ordered
    obtain ⟨hdom,hnum⟩ := gate_ok B u hu j s hg
    obtain ⟨he,hd⟩ := agree s u v j hw₁ (fun i h => by simp [u,h])
    rw [he,s.eval_toExpression] at hnum
    have hn : ∀ i, i<j+1 → FixedInterval.contains scale (B i).bounds (Function.update v j (Expr.eval v s.expr) i) := by
      intro i hi
      by_cases h : i=j
      · simpa [h] using hnum
      · simpa only [Function.update_of_ne h] using hv i (by omega)
    have hh := ih (j+1) _ hn hw₂ ht
    refine ⟨⟨hd.mp hdom,?_⟩,fun i hi => hh.2 i (by simp only [List.length_cons] at hi; omega)⟩
    simpa only [s.eval_toExpression] using hh.1

theorem physicalRegister (h : CalibrationEnclosures) (x : Fin 3 → ℝ) (i : Fin 96) :
    runReal weightedNode.code 69 (localPhysical h i x) 1256 =
      latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node i) := by
  let v := localPhysical h i x
  let V := runReal weightedNode.code 69 v
  have hp (j : ℕ) (hj : j<69) : V j = localPhysical h i x j :=
    runReal_preserves_inputs _ _ _ hj
  have eqn := node_physical_value h i x V hp
  rw [← weighted_expansion] at eqn
  change V 44 * term1256 realArithmetic V = _ at eqn
  rw [hp 44 (by decide),(localPhysical_sample h i x).2.1] at eqn
  change Gauss.weight i * term1256 realArithmetic V = Gauss.weight i * _ at eqn
  exact (term1256_correct V (nodeEquations_run v)).symm.trans
    (mul_left_cancel₀ (Gauss.weight_pos i).ne' eqn)

theorem integrand_bound (h : CalibrationEnclosures) (x : Fin 3 → ℝ) (i : Fin 96)
    (B : ℕ → LeafTrace.Box) (hc : check B 69 weightedNode.code = true)
    (hv : ∀ j, j<69 → FixedInterval.contains scale (B j).bounds (localPhysical h i x j)) :
    ((endpoints (B 1256)).lo : ℝ) ≤ latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node i) := by
  have hh := sound B weightedNode.code 69 (localPhysical h i x) hv weightedNode.valid hc
  have hm := (hh.2 1256 (weightedNode.next_eq.symm ▸ (by decide : 1256<1258))).1
  rw [← physicalRegister h x i]
  have hd : 0 < (scale:ℝ) := by norm_num [scale]
  simpa only [endpoints,Rat.cast_div,Rat.cast_intCast] using (div_le_iff₀ hd).mpr hm

end Smale7.Fast.Quick

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ProgramBlock

noncomputable section
namespace Smale7.C07
open LeanCert.Core

def gateAt (p : Program) (base i : ℕ) : Instruction := (p[i-base]?).getD (.copy 0)

deriving instance DecidableEq for Expression

/-- An instruction lookup with a proof that its indices refer to the flattened program. -/
structure GateLookup {a b : ℕ} (p : ProgramBlock a b) where
  read : ℕ → Instruction
  correct : ∀ i, a ≤ i → i < b → gateAt p.code a i = read i

def GateLookup.ofBlock {a b : ℕ} (p : ProgramBlock a b) : GateLookup p :=
  ⟨gateAt p.code a, fun _ _ _ => rfl⟩

def GateLookup.join {a b c : ℕ} {p : ProgramBlock a b} {q : ProgramBlock b c}
    (x : GateLookup p) (y : GateLookup q) : GateLookup (p.append q) where
  read i := if i < b then x.read i else y.read i
  correct i ha hc := by
    have hlen := p.next_eq
    by_cases h : i < b
    · rw [if_pos h,← x.correct i ha h]
      unfold gateAt
      change ((p.code++q.code)[i-a]?).getD _ = _
      rw [List.getElem?_append_left (by omega : i-a < p.code.length)]
    · rw [if_neg h,← y.correct i (by omega) hc]
      unfold gateAt
      change ((p.code++q.code)[i-a]?).getD _ = _
      rw [List.getElem?_append_right (by omega : p.code.length ≤ i-a),
        show i-a-p.code.length = i-b by omega]

private theorem eval_agrees_before (e : Expression) {b : ℕ} {x y : ℕ → ℝ}
    (h : e.varsLT b = true) (he : ∀ i, i < b → x i = y i) : e.eval x = e.eval y := by
  induction e with
  | constant q => rfl
  | var k => exact he k (by simpa [Expression.varsLT] using h)
  | _ => simp_all [Expression.varsLT,Expression.eval,Bool.and_eq_true]

theorem runReal_preserves_inputs (p : Program) (b : ℕ) (v : ℕ → ℝ) {k : ℕ} (hk : k < b) :
    runReal p b v k = v k := by
  induction p generalizing b v with
  | nil => rfl
  | cons op p ih =>
    unfold runReal
    rw [ih (b+1) _ (by omega),Function.update_of_ne hk.ne]

theorem runReal_gate (p : Program) (b : ℕ) (v : ℕ → ℝ)
    (hw : wellFormed (p.map Instruction.toExpression) b = true)
    {k : ℕ} (hk : b ≤ k) (he : k < b+p.length) :
    runReal p b v k = (gateAt p b k).toExpression.eval (runReal p b v) := by
  induction p generalizing b v with
  | nil => simp only [List.length_nil,Nat.add_zero] at he; omega
  | cons op p ih =>
    obtain ⟨hop,hp⟩ := Bool.and_eq_true_iff.mp hw
    let v' := Function.update v b (Expr.eval v op.expr)
    change runReal p (b+1) v' k = (gateAt (op::p) b k).toExpression.eval (runReal p (b+1) v')
    by_cases h : k = b
    · subst k
      simp only [gateAt,Nat.sub_self,List.getElem?_cons_zero,Option.getD_some]
      rw [runReal_preserves_inputs p _ v' (Nat.lt_succ_self _)]
      change Function.update v b _ b = _
      rw [Function.update_self,← op.eval_toExpression]
      apply eval_agrees_before op.toExpression hop
      intro i hi
      rw [runReal_preserves_inputs p _ v' (by omega)]
      exact (Function.update_of_ne hi.ne _ _).symm
    · have hs : k-b = (k-(b+1))+1 := by omega
      have eqg : gateAt (op::p) b k = gateAt p (b+1) k := by
        simp [gateAt,hs]
      rw [eqg]
      exact ih (b+1) v' hp (by omega) (by simp only [List.length_cons] at he; omega)

theorem fixed_by_equations (p : Program) (b : ℕ) (v : ℕ → ℝ)
    (hp : ∀ i, b ≤ i → i < b+p.length → v i = (gateAt p b i).toExpression.eval v) :
    runReal p b v = v := by
  induction p generalizing b with
  | nil => rfl
  | cons op p ih =>
    have h := hp b le_rfl (by simp)
    simp only [gateAt,Nat.sub_self,List.getElem?_cons_zero,Option.getD_some,Instruction.eval_toExpression] at h
    rw [runReal,← h,Function.update_eq_self]
    apply ih
    intro i hi he
    have hs : i-b = (i-(b+1))+1 := by omega
    simpa [gateAt,hs] using hp i (by omega) (by simp only [List.length_cons]; omega)

/-- A local calculation can reuse an arbitrary set of registers from a longer
program. Every local instruction must be identified with the corresponding
instruction and its renamed operands. -/
theorem projected_run {a b : ℕ} (P : ProgramBlock a b) (v : ℕ → ℝ)
    (p : Program) (c : ℕ) (ρ : ℕ → ℕ)
    (hr : ∀ i, c ≤ i → i < c+p.length → a ≤ ρ i ∧ ρ i < b)
    (hop : ∀ i, c ≤ i → i < c+p.length →
      ((gateAt p c i).toExpression.rename ρ) = (gateAt P.code a (ρ i)).toExpression) :
    runReal p c (fun i => runReal P.code a v (ρ i)) = (fun i => runReal P.code a v (ρ i)) := by
  apply fixed_by_equations
  intro i hi he
  obtain ⟨hl,hu⟩ := hr i hi he
  rw [← (gateAt p c i).toExpression.eval_rename,hop i hi he]
  exact runReal_gate P.code a v P.valid hl (P.next_eq.symm ▸ hu)

def projectionCheck {a b c d : ℕ} {p : ProgramBlock a b} {q : ProgramBlock c d}
    (small : GateLookup p) (large : GateLookup q) (ρ : ℕ → ℕ) (j : ℕ) : Bool :=
  decide (c ≤ ρ j ∧ ρ j < d ∧ ((small.read j).toExpression.rename ρ) = (large.read (ρ j)).toExpression)

theorem checked_projection {a b c d : ℕ} (p : ProgramBlock a b) (q : ProgramBlock c d)
    (small : GateLookup p) (large : GateLookup q) (ρ : ℕ → ℕ)
    (h : ∀ k : Fin (b-a), projectionCheck small large ρ (a+k.val) = true) (v : ℕ → ℝ) :
    runReal p.code a (fun i => runReal q.code c v (ρ i)) = (fun i => runReal q.code c v (ρ i)) := by
  have checked (j : ℕ) (h₁ : a ≤ j) (h₂ : j < a+p.code.length) :
      c ≤ ρ j ∧ ρ j < d ∧ ((small.read j).toExpression.rename ρ) = (large.read (ρ j)).toExpression := by
    have hlen := p.next_eq
    have hc := h ⟨j-a,by omega⟩
    rw [show a+(j-a) = j by omega] at hc
    exact of_decide_eq_true hc
  apply projected_run q v p.code a ρ
  · intro i hi he
    exact ⟨(checked i hi he).1,(checked i hi he).2.1⟩
  · intro i hi he
    obtain ⟨low,high,hgate⟩ := checked i hi he
    rw [small.correct i hi (p.next_eq ▸ he),large.correct _ low high]
    exact hgate

end Smale7.C07

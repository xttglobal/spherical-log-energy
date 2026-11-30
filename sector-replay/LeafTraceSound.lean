/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FixedTrace
import ProgramBlock

noncomputable section
namespace LeafTrace
open Smale7 Smale7.C07 LeanCert.Core SphericalLogEnergy.Sector FixedTrace

structure Box where
  bounds : FixedInterval
  ordered : bounds.lo ≤ bounds.hi

def box (a b : ℤ) : Box := ⟨⟨min a b,max a b⟩,min_le_max ..⟩

instance : Inhabited Box := ⟨box 0 0⟩

theorem check_join (W : ℕ → FixedInterval) {a b c : ℕ}
    (p : ProgramBlock a b) (q : ProgramBlock b c)
    (hp : check W a p.code = true) (hq : check W b q.code = true) :
    check W a (p.append q).code = true := by
  change check W a (p.code++q.code) = true
  rw [check_append,p.next_eq,hp,hq] <;> rfl

private theorem eval_agrees (e : Expression) {b : ℕ} {x y : ℕ → ℝ}
    (h : e.varsLT b = true) (he : ∀ i, i < b → x i = y i) :
    e.eval x = e.eval y := by
  induction e with
  | constant q => rfl
  | var k => exact he k (by simpa [Expression.varsLT] using h)
  | _ => simp_all [Expression.varsLT,Expression.eval,Bool.and_eq_true]

theorem run_agrees (p : Program) (b : ℕ) (x y : ℕ → ℝ)
    (hw : wellFormed (p.map Instruction.toExpression) b = true)
    (he : ∀ i, i < b → x i = y i) :
    ∀ i, i < b+p.length → runReal p b x i = runReal p b y i := by
  induction p generalizing b x y with
  | nil => simpa only [List.length_nil,Nat.add_zero,runReal] using he
  | cons s p ih =>
    obtain ⟨hs,hp⟩ := Bool.and_eq_true_iff.mp hw
    have hv : Expr.eval x s.expr = Expr.eval y s.expr := by
      rw [← s.eval_toExpression,← s.eval_toExpression]
      exact eval_agrees s.toExpression hs he
    intro i hi
    apply ih (b+1) _ _ hp _ i (by simp only [List.length_cons] at hi; omega)
    intro k hk
    by_cases h : k = b
    · subst k
      simpa only [Function.update_self] using hv
    · simp only [Function.update_of_ne h]
      exact he k (by omega)

theorem lower (B : ℕ → Box) {a b : ℕ} (p : ProgramBlock a b)
    (hc : check (fun i => (B i).bounds) a p.code = true) (v : ℕ → ℝ)
    (hv : ∀ i, i < a → FixedInterval.contains scale (B i).bounds (v i)) {i : ℕ} (hi : i < b) :
    ((B i).bounds.lo:ℝ)/scale ≤ runReal p.code a v i := by
  let W (j : ℕ) := (B j).bounds
  let x (j : ℕ) := if j < a then v j else (W j).lo/(scale:ℝ)
  have hd : 0 < (scale:ℝ) := by norm_num [scale]
  have hx (j : ℕ) : FixedInterval.contains scale (W j) (x j) := by
    by_cases hj : j < a
    · simpa only [x,if_pos hj] using hv j hj
    · simp only [x,if_neg hj,FixedInterval.contains,div_mul_cancel₀ _ hd.ne',le_refl,true_and]
      exact_mod_cast (B j).ordered
  have h := (checked W p.code a x hx hc i).1
  have he := run_agrees p.code a x v p.valid (fun j hj => by simp [x,hj]) i (p.next_eq.symm ▸ hi)
  rw [he] at h
  exact (div_le_iff₀ hd).mpr h

end LeafTrace

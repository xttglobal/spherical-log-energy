/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RadialRolle
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace Smale7.Fast.Profile.PhysicalCells
open Set
set_option backward.isDefEq.respectTransparency false

/-- The four entries are value, derivative, half the second derivative and
one sixth of the third derivative. -/
structure J (α : Type) where
  v : α
  d : α
  h : α
  k : α

structure Ops (α : Type) where
  q : ℚ → α
  add : α → α → α
  neg : α → α
  mul : α → α → α
  inv : α → α
  log : α → α

namespace Ops
variable {α : Type} (A : Ops α)

def lift (x : α) : J α := ⟨x,A.q 0,A.q 0,A.q 0⟩
def input (x : α) : J α := ⟨x,A.q 1,A.q 0,A.q 0⟩
def plus (x y : J α) : J α := ⟨A.add x.v y.v,A.add x.d y.d,A.add x.h y.h,A.add x.k y.k⟩
def minus (x : J α) : J α := ⟨A.neg x.v,A.neg x.d,A.neg x.h,A.neg x.k⟩
def prod (x y : J α) : J α :=
  ⟨A.mul x.v y.v,A.add (A.mul x.d y.v) (A.mul x.v y.d),
   A.add (A.mul x.h y.v) (A.add (A.mul x.d y.d) (A.mul x.v y.h)),
   A.add (A.mul x.k y.v) (A.add (A.mul x.h y.d) (A.add (A.mul x.d y.h) (A.mul x.v y.k)))⟩

def recip (x : J α) : J α :=
  let z := A.inv x.v
  let b := A.neg (A.mul z (A.mul x.d z))
  let c := A.neg (A.mul z (A.add (A.mul x.h z) (A.mul x.d b)))
  let e := A.neg (A.mul z (A.add (A.mul x.k z) (A.add (A.mul x.h b) (A.mul x.d c))))
  ⟨z,b,c,e⟩

def logarithm (x : J α) : J α :=
  let z := A.recip x
  ⟨A.log x.v,A.mul x.d z.v,
   A.add (A.mul x.h z.v) (A.mul (A.q (1/2)) (A.mul x.d z.d)),
   A.add (A.mul x.k z.v) (A.add (A.mul (A.q (2/3)) (A.mul x.h z.d)) (A.mul (A.q (1/3)) (A.mul x.d z.h)))⟩
end Ops

noncomputable def reals : Ops ℝ := ⟨Rat.cast,(·+·),Neg.neg,(·*·),Inv.inv,Real.log⟩

def Smooth (D : Set ℝ) (f : ℝ → J ℝ) : Prop :=
  ∀ t ∈ D, HasDerivAt (fun x => (f x).v) (f t).d t ∧
    HasDerivAt (fun x => (f x).d) (2*(f t).h) t ∧ HasDerivAt (fun x => (f x).h) (3*(f t).k) t

theorem smooth_lift (D : Set ℝ) (a : ℝ) : Smooth D (fun _ => reals.lift a) := by
  intro t _
  dsimp [Ops.lift,reals]
  simp only [Rat.cast_zero,mul_zero]
  exact ⟨hasDerivAt_const t a,hasDerivAt_const t (0:ℝ),hasDerivAt_const t (0:ℝ)⟩

theorem smooth_input (D : Set ℝ) : Smooth D (fun s => reals.input s) := by
  intro t _
  dsimp [Ops.input,reals]
  simp only [Rat.cast_zero,Rat.cast_one,mul_zero]
  exact ⟨hasDerivAt_id t,hasDerivAt_const t (1:ℝ),hasDerivAt_const t (0:ℝ)⟩

namespace Smooth
variable {D : Set ℝ} {f g : ℝ → J ℝ}

theorem add (hf : Smooth D f) (hg : Smooth D g) : Smooth D (fun t => reals.plus (f t) (g t)) := by
  intro t ht
  obtain ⟨a,b,c⟩ := hf t ht
  obtain ⟨u,v,w⟩ := hg t ht
  refine ⟨a.add u,(b.add v).congr_deriv ?_,(c.add w).congr_deriv ?_⟩ <;> dsimp [Ops.plus,reals] <;> ring

theorem neg (hf : Smooth D f) : Smooth D (fun t => reals.minus (f t)) := by
  intro t ht
  obtain ⟨a,b,c⟩ := hf t ht
  refine ⟨a.neg,b.neg.congr_deriv ?_,c.neg.congr_deriv ?_⟩ <;> dsimp [Ops.minus,reals] <;> ring

theorem mul (hf : Smooth D f) (hg : Smooth D g) : Smooth D (fun t => reals.prod (f t) (g t)) := by
  intro t ht
  obtain ⟨a,b,c⟩ := hf t ht
  obtain ⟨u,v,w⟩ := hg t ht
  refine ⟨a.mul u,?_,?_⟩
  · dsimp [Ops.prod,reals]
    apply ((b.mul u).add (a.mul v)).congr_deriv
    ring
  · dsimp [Ops.prod,reals]
    apply ((c.mul u).add ((b.mul v).add (a.mul w))).congr_deriv
    ring

theorem inv (hf : Smooth D f) (hn : ∀ t∈D, (f t).v≠0) : Smooth D (fun t => reals.recip (f t)) := by
  intro t ht
  obtain ⟨a,b,c⟩ := hf t ht
  let z (x : ℝ) := (f x).v⁻¹
  have nz := hn t ht
  have dz : HasDerivAt z (reals.recip (f t)).d t := by
    dsimp [z,Ops.recip,reals]
    apply (a.inv nz).congr_deriv
    field_simp [nz] <;> ring
  have db : HasDerivAt (fun x => (reals.recip (f x)).d) (2*(reals.recip (f t)).h) t := by
    dsimp only [Ops.recip,reals]
    apply (dz.mul (b.mul dz)).neg.congr_deriv
    dsimp [z,Ops.recip,reals]
    field_simp [nz] <;> ring
  refine ⟨dz,db,?_⟩
  dsimp only [Ops.recip,reals]
  apply (dz.mul ((c.mul dz).add (b.mul db))).neg.congr_deriv
  dsimp [z,Ops.recip,reals]
  field_simp [nz] <;> ring

theorem log (hf : Smooth D f) (hn : ∀ t∈D, (f t).v≠0) : Smooth D (fun t => reals.logarithm (f t)) := by
  intro t ht
  obtain ⟨a,b,c⟩ := hf t ht
  obtain ⟨z,v,_⟩ := (hf.inv hn) t ht
  have nz := hn t ht
  dsimp only [Ops.logarithm,reals]
  constructor
  · apply (a.log nz).congr_deriv
    simp [Ops.recip,reals,div_eq_mul_inv]
  constructor
  · apply (b.mul z).congr_deriv
    dsimp [Ops.recip,reals]; push_cast; ring
  · apply ((c.mul z).add ((b.mul v).const_mul ((1/2:ℚ):ℝ))).congr_deriv
    dsimp [Ops.recip,reals]; push_cast; ring
end Smooth
end Smale7.Fast.Profile.PhysicalCells

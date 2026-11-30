/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeComputation

namespace SphericalLogEnergy.Sector.NodeArithmetic

/-- A map which interprets instructions in another arithmetic preserves the whole summand. -/
structure Hom {α β : Type} (A : NodeArithmetic α) (B : NodeArithmetic β) (f : α → β) : Prop where
  nat : ∀ n, f (A.nat n) = B.nat n
  minusOne : f A.minusOne = B.minusOne
  add : ∀ x y, f (A.add x y) = B.add (f x) (f y)
  neg : ∀ x, f (A.neg x) = B.neg (f x)
  mul : ∀ x y, f (A.mul x y) = B.mul (f x) (f y)
  inv : ∀ x, f (A.inv x) = B.inv (f x)
  sin : ∀ x, f (A.sin x) = B.sin (f x)
  cos : ∀ x, f (A.cos x) = B.cos (f x)
  log : ∀ x, f (A.log x) = B.log (f x)

variable {α β : Type} {A : NodeArithmetic α} {B : NodeArithmetic β} {f : α → β} (h : Hom A B f)
include h

theorem Hom.horner (c : ℕ → α) (x : α) (j n : ℕ) :
    f (A.horner c x j n) = B.horner (fun k => f (c k)) (f x) j n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp only [NodeArithmetic.horner,h.add,h.mul,ih]

theorem Hom.multiple (x : α) (n : ℕ) : f (A.multiple x n) = B.multiple (f x) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [NodeArithmetic.multiple,h.mul,ih]

theorem Hom.sum (g : ℕ → α) (n : ℕ) : f (A.sum g n) = B.sum (fun k => f (g k)) n := by
  induction n with
  | zero => exact h.nat 0
  | succ n ih => simp only [NodeArithmetic.sum,h.add,ih]

theorem Hom.shiftedSum (g : ℕ → α) (u : α) (n : ℕ) :
    f (A.shiftedSum g u n) = B.shiftedSum (fun k => f (g k)) (f u) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [NodeArithmetic.shiftedSum,h.add,ih]

theorem Hom.triangle (g : ℕ → ℕ → α) (n : ℕ) :
    f (A.triangle g n) = B.triangle (fun k j => f (g k j)) n := by
  induction n with
  | zero => exact h.nat 0
  | succ n ih => simp only [NodeArithmetic.triangle,h.shiftedSum,ih]

omit h in
private theorem mapCase (g : ℕ → α) (u : α) (n : ℕ) :
    f (n.casesOn u g) = n.casesOn (f u) (fun k => f (g k)) := by cases n <;> rfl

theorem Hom.weighted (v : ℕ → α) : f (A.weighted v) = B.weighted (fun i => f (v i)) := by
  unfold NodeArithmetic.weighted
  simp only [NodeArithmetic.sub,NodeArithmetic.div,NodeArithmetic.sq,NodeArithmetic.cube,h.horner,
    h.sum,h.triangle,h.multiple,h.add,h.mul,h.neg,h.inv,h.sin,h.cos,h.log,h.nat,h.minusOne,apply_ite f,mapCase]

end SphericalLogEnergy.Sector.NodeArithmetic

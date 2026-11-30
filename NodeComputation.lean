/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SectorNode

noncomputable section
namespace SphericalLogEnergy.Sector
open Finset

/-- The arithmetic operations used by the compiled weighted quadrature summand. -/
structure NodeArithmetic (α : Type) where
  nat : ℕ → α
  minusOne : α
  add : α → α → α
  neg : α → α
  mul : α → α → α
  inv : α → α
  sin : α → α
  cos : α → α
  log : α → α

namespace NodeArithmetic
variable {α : Type} (A : NodeArithmetic α)

def sub (x y : α) := A.add x (A.neg y)
def div (x y : α) := A.mul x (A.inv y)
def sq (x : α) := A.mul (A.nat 1) (A.mul x x)
def cube (x : α) := A.mul (A.mul (A.nat 1) x) (A.mul x x)

def horner (c : ℕ → α) (x : α) : ℕ → ℕ → α
  | j,0 => c j
  | j,n+1 => A.add (A.mul (horner c x (j+1) n) x) (c j)

def multiple (x : α) : ℕ → α
  | 0 => x
  | n+1 => A.mul (multiple x n) x

def sum (f : ℕ → α) : ℕ → α
  | 0 => A.nat 0
  | n+1 => A.add (sum f n) (f n)

def shiftedSum (f : ℕ → α) (init : α) : ℕ → α
  | 0 => init
  | n+1 => A.add (shiftedSum f init n) (f n)

def triangle (f : ℕ → ℕ → α) : ℕ → α
  | 0 => A.nat 0
  | n+1 => A.shiftedSum (f n) (triangle f n) (n+1)

/-- Input indices are the 69 slots of the canonical weighted summand, in their
order in the full program after dropping the two unused global inputs. -/
def weighted (v : ℕ → α) : α :=
  let d := v 0
  let m := v 1
  let w := v 2
  let pi := v 6
  let d2 := v 7
  let r2 := v 8
  let cc (k : ℕ) := v (9+k)
  let sc (k : ℕ) := v (22+k)
  let coeff (k : ℕ) := v (31+k)
  let x := v 43
  let weight := v 44
  let theta := A.add m (A.mul w x)
  let ct := A.cos theta
  let tn := A.div (A.sin theta) ct
  let s := A.sq (A.div d ct)
  let ls := A.div (A.log s) (A.nat 2)
  let cc0 := A.horner cc (A.sub r2 d2) 0 12
  let norm := A.mul cc0 (A.horner sc (A.sq cc0) 0 8)
  let cv := A.horner cc (A.sub s d2) 0 12
  let cs := A.horner (fun k => A.mul (cc (k+1)) (A.nat (k+1))) (A.sub s d2) 0 11
  let sv := A.horner sc (A.sq cv) 0 8
  let ss := A.horner (fun k => A.mul (sc (k+1)) (A.nat (k+1))) (A.sq cv) 0 7
  let f := A.add (A.neg (A.log (A.div (A.mul cv sv) norm))) (A.mul pi (A.sub s r2))
  let fs := A.sub pi (A.mul cs (A.add (A.div (A.nat 1) cv) (A.div (A.mul (A.mul cv (A.nat 2)) ss) sv)))
  let q := A.add (A.neg ls) (A.div (A.mul pi s) (A.nat 2))
  let amp := A.div (A.mul w (A.nat 6)) pi
  let rn (k : ℕ) := A.mul (A.multiple (A.cube s) k) (coeff k)
  let sign (k : ℕ) := if k%2 = 0 then A.minusOne else A.nat 1
  let D (k : ℕ) := A.mul (rn k) (A.add (A.mul (A.sq amp) (A.sub (v (45+k)) (sign k))) (sign k))
  let E (k : ℕ) := A.mul (A.mul (A.mul (A.neg amp) (A.nat (6*(k+1)))) (rn k)) (v (57+k))
  let nsum := A.sum (fun k => A.mul (D k) (A.nat (6*(k+1)))) 12
  let sinesum := A.sum (fun k => A.mul (A.mul (rn k) (A.nat (6*(k+1)))) (v (57+k))) 12
  let d0 := A.sub (A.sub (A.sub f q) (v 5)) (A.sum D 12)
  let e0 := A.add (A.mul (A.sub (A.sub (A.sub (A.add (A.mul (A.mul s (A.nat 2)) fs) (A.nat 1))
    (A.mul pi s)) nsum) (A.mul d0 (A.nat 2))) tn) (A.mul amp sinesum)
  let dr := fun i : ℕ => i.casesOn d0 D
  let da := fun i : ℕ => i.casesOn e0 E
  let order := fun i : ℕ => if i = 0 then 2 else 6*i
  let pair := fun i j => A.div (A.mul (A.add (A.mul (A.mul (dr i) (A.nat (order i*order j))) (dr j))
    (A.mul (da i) (da j))) (A.nat (if i = j then 1 else 2))) (A.nat (order i+order j))
  let radial := A.add (A.sub (A.div (A.mul pi (A.sq s)) (A.nat 8)) (A.div s (A.nat 2)))
    (A.div ls (A.mul pi (A.nat 2)))
  let integrand := A.sub (A.sub (A.sub (A.sub radial (A.mul f (A.sub s (A.div (A.nat 1) pi))))
    (A.div (A.triangle pair 13) (A.mul pi (A.nat 2)))) (A.div (A.mul (v 3) s) (A.nat 2))) (v 4)
  A.mul weight integrand

end NodeArithmetic
end SphericalLogEnergy.Sector

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RadialModel
import RadialSeries

namespace Smale7.Fast.Profile.PolynomialForm.Enclosure
open LeanCert.Core PhysicalCells

def zeroBox := IntervalRat.singleton 0

/-- A finite coefficient array extended by the exact zero interval. -/
structure Seq where
  data : Array IntervalRat

instance : CoeFun Seq (fun _ => ℕ → IntervalRat) := ⟨fun s k => s.data[k]?.getD zeroBox⟩

def pack (d : ℕ) (f : ℕ→IntervalRat) : Seq :=
  ⟨Array.ofFn (fun k : Fin (d+1) => f k.val)⟩

/-- Skip exact zeros before multiplying. Most vector entries are monomials. -/
def times (a b : IntervalRat) : IntervalRat :=
  if (a.lo=0 ∧ a.hi=0) ∨ (b.lo=0 ∧ b.hi=0) then zeroBox else boxes.mul a b

def sumBox : (n : ℕ) → (Fin n → IntervalRat) → IntervalRat
  | 0,_ => zeroBox
  | n+1,f => boxes.add (sumBox n (fun i => f i.castSucc)) (f (Fin.last n))

def mono (d j : ℕ) (a : IntervalRat) := pack d (fun k => if k=j then a else zeroBox)

def negate (d : ℕ) (a : Seq) := pack d (fun k => boxes.neg (a k))

def scale (d : ℕ) (v : IntervalRat) (a : Seq) := pack d (fun k => times v (a k))

/-- Materialize the finite vector so every coefficient index reuses its summands. -/
structure Family (n : ℕ) (α : Type) where
  data : Vector α n

instance : CoeFun (Family n α) (fun _ => Fin n→α) := ⟨fun a k => a.data[k.val]⟩

def tabulate {n : ℕ} (v : Fin n→α) : Family n α := ⟨Vector.ofFn v⟩

def total (n d : ℕ) (a : Fin n → Seq) :=
  let v := tabulate a
  pack d (fun k => sumBox n (fun i => v i k))

def cauchy (d e : ℕ) (a b : Seq) := pack (d+e) fun k =>
  sumBox (k+1) fun j => times (a j.val) (b (k-j.val))

def hornerBox (a : ℕ→IntervalRat) (z : IntervalRat) : ℕ → ℕ → IntervalRat
  | j,0 => a j
  | j,n+1 => boxes.add (times (hornerBox a z (j+1) n) z) (a j)

end Smale7.Fast.Profile.PolynomialForm.Enclosure

namespace Smale7.Fast.Profile.PolynomialForm
open SphericalLogEnergy SphericalLogEnergy.Sector LeanCert.Core Polynomial Finset
open scoped Polynomial BigOperators
open PhysicalCells Enclosure

def field (p : Polys) (f : Fin 9) : ℝ[X] :=
  ![p.eb,p.bb,p.ew,p.bw,p.ww,p.hh,p.he,p.tb,p.tw] f

def degree (f : Fin 9) : ℕ := ![12,24,12,24,24,24,12,12,12] f

/-- Each trigonometric input uses the corresponding calibrated harmonic at this node. -/
def phaseBox (i : Fin 96) (k : Fin 12) (imag : Bool) : IntervalRat :=
  let b := Gauss.phaseRows[i.val]!.bounds[k.val]!
  archiveBox (if imag then ⟨b.imLo,b.imHi⟩ else ⟨b.reLo,b.reHi⟩)

def harmonicBox (k : Fin 12) := archiveBox Archive.harmonicBounds[k.val]!

def signBox (k : Fin 12) := IntervalRat.singleton ((-1:ℚ)^(k.val+1))

def orderBox (k : Fin 12) := IntervalRat.singleton (harmonicOrder k:ℚ)

def bAmp (k : Fin 12) := times (harmonicBox k) (signBox k)

def wAmp (i : Fin 96) (k : Fin 12) :=
  times (harmonicBox k) (boxes.add (phaseBox i k false) (boxes.neg (signBox k)))

def hAmp (i : Fin 96) (k : Fin 12) :=
  times (times (orderBox k) (harmonicBox k)) (phaseBox i k true)

def harmonicPoly (a : Fin 12→IntervalRat) (k : Fin 12) := mono 12 (k.val+1) (a k)

def radialVector (a : Fin 12→Seq) : Family 13 Seq :=
  let s := negate 12 (total 12 12 a)
  tabulate fun j => scale 12 (IntervalRat.singleton (modeOrder j:ℚ)) (Fin.cases s a j)

def angularVector (a : Fin 12→Seq) : Family 13 Seq :=
  let s := total 12 12 a
  tabulate (Fin.cases s (fun k => negate 12 (a k)))

def axisBox (j : Fin 13) := mono 0 0 (if j=0 then IntervalRat.singleton 1 else zeroBox)

def weight (i j : Fin 13) : ℚ := ((modeOrder i:ℚ)+modeOrder j)⁻¹

def bilinear (d e : ℕ) (a b : Fin 13→Seq) : Seq :=
  total 13 (d+e) fun i => total 13 (d+e) fun j =>
    scale (d+e) (IntervalRat.singleton (weight i j)) (cauchy d e (a i) (b j))

def tangent (a : Fin 12→Seq) := total 12 12 fun k =>
  scale 12 (IntervalRat.singleton (2-(harmonicOrder k:ℚ))) (a k)

/-- Compile the nine polynomial coefficient arrays once at a fixed Gauss phase. -/
def phaseRanges (i : Fin 96) : Vector Seq 9 :=
  let db := tabulate (harmonicPoly bAmp)
  let dw := tabulate (harmonicPoly (wAmp i))
  let b := radialVector db
  let w := radialVector dw
  let h := angularVector (tabulate (harmonicPoly (hAmp i)))
  #v[bilinear 0 12 axisBox b,bilinear 12 12 b b,bilinear 0 12 axisBox w,
    bilinear 12 12 b w,bilinear 12 12 w w,bilinear 12 12 h h,bilinear 12 0 h axisBox,
    tangent db,tangent dw]

def range (i : Fin 96) (f : Fin 9) (k : ℕ) : IntervalRat := ((phaseRanges i).get f) k

end Smale7.Fast.Profile.PolynomialForm

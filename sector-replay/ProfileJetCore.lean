/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ProfileJetTrace
import RadialSeries
import FiniteTranslation

namespace Smale7.Fast.Profile.ProfileJets
open LeanCert.Core PhysicalCells PolynomialForm
open SphericalLogEnergy SphericalLogEnergy.Sector Set
open scoped Polynomial
set_option maxHeartbeats 220000

/-- Collect all six radial functions from a common edge trace and nine Horner evaluations. -/
inductive Input where
  | base (b : Base)
  | poly (f : Fin 9)

def trace (b : Base) : Term Input := Term.var (.base b)
def source (a : Source) : Term Input := trace (.src a)
def value (f : Fin 9) : Term Input := Term.var (.poly f)

def formula (k : Fin 6) : Term Input :=
  let s := source .radius
  let π' := source .piValue
  let ip := source .piInv
  let l := trace .logRadius
  let e := trace .edge
  let x := e - (-l * Term.rat (1/2) + π'*s*Term.rat (1/2)) - source .shift
  let b := π'*Term.pow s 2*Term.rat (1/8)-s*Term.rat (1/2)+l*(Term.rat (1/4)*ip)
    -e*(s-ip)-source .alpha*s*Term.rat (1/2)-source .beta
  let ip2 := Term.rat (1/2)*ip
  ![b-(Term.pow x 2+4*x*value 0+value 1)*ip2,
    (4*x*value 2+2*value 3+value 5)*ip2,value 4*ip2,value 6*ip,
    2*s*trace .slope+1-π'*s-2*x+value 7,value 8] k

theorem formula_polynomial (k : Fin 6) : (formula k).polynomial = true := by
  fin_cases k <;> rfl

def zJet (A : Ops α) (t : α) : J α :=
  let s := A.input t
  A.prod (A.prod s s) s

def hornerJet (A : Ops α) (a : ℕ → α) (z : J α) : ℕ → ℕ → J α
  | j,0 => A.lift (a j)
  | j,n+1 => A.plus (A.prod (hornerJet A a z (j+1) n) z) (A.lift (a j))

theorem hornerJet_value (a : ℕ → ℝ) (z : J ℝ) (j n : ℕ) :
    (hornerJet reals a z j n).v = Sector.horner a z.v j n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    change (hornerJet reals a z (j+1) n).v*z.v+a j = Sector.horner a z.v (j+1) n*z.v+a j
    rw [ih]

theorem hornerJet_smooth {D : Set ℝ} {z : ℝ → J ℝ} (hs : Smooth D z)
    (a : ℕ → ℝ) (j n : ℕ) : Smooth D (fun s => hornerJet reals a (z s) j n) := by
  induction n generalizing j with
  | zero => exact smooth_lift _ _
  | succ n ih => exact ((ih (j+1)).mul hs).add (smooth_lift _ _)

theorem hornerJet_mem {a : ℕ → ℝ} {b : ℕ → IntervalRat} (hm : ∀ j, a j ∈ b j)
    {z : J ℝ} {Z : J IntervalRat} (hz : InJ z Z) (j n : ℕ) :
    InJ (hornerJet reals a z j n) (hornerJet boxes b Z j n) := by
  induction n generalizing j with
  | zero => exact in_lift (hm j)
  | succ n ih => exact ((ih (j+1)).mul hz).add (in_lift (hm j))

abbrev Phase (α : Type) := Fin 9 → ℕ → α

noncomputable def phaseJet (i : Fin 96) (p : Phase ℝ) (d : Fin 9 → ℕ) (s : ℝ) :
    Input → J ℝ
  | .base b => baseJet i b s
  | .poly f => hornerJet reals (p f) (zJet reals s) 0 (d f)

def phaseBoundsWith (base : Base → J IntervalRat)
    (a : Phase IntervalRat) (d : Fin 9 → ℕ) (D : IntervalRat) : Input → J IntervalRat :=
  let z := zJet boxes D
  fun
    | .base b => base b
    | .poly f => hornerJet boxes (a f) z 0 (d f)

noncomputable def evalJet (i : Fin 96) (p : Phase ℝ) (d : Fin 9 → ℕ) (k : Fin 6) (s : ℝ) :
    J ℝ := (formula k).jet reals (phaseJet i p d s)

def phaseBounds (a : Phase IntervalRat) (d : Fin 9 → ℕ) (D : IntervalRat) : Input → J IntervalRat :=
  phaseBoundsWith (traceBounds D) a d D

def evalBoundsWith (base : Base → J IntervalRat)
    (a : Phase IntervalRat) (d : Fin 9 → ℕ) (D : IntervalRat) :
    Fin 6 → J IntervalRat :=
  let input := phaseBoundsWith base a d D
  fun k => (formula k).jet boxes input

def evalBounds (a : Phase IntervalRat) (d : Fin 9 → ℕ) (D : IntervalRat) : Fin 6 → J IntervalRat :=
  evalBoundsWith (traceBounds D) a d D

theorem evalJet_sound (i : Fin 96) {p : Phase ℝ} {a : Phase IntervalRat}
    (d : Fin 9 → ℕ) (D : IntervalRat) (guard : guards D = true)
    (hm : ∀ f j, p f j ∈ a f j) (k : Fin 6) :
    Smooth D.toSet (evalJet i p d k) ∧ ∀ s ∈ D, InJ (evalJet i p d k s) (evalBounds a d D k) := by
  refine Term.sound (D := D.toSet) (fun x s => phaseJet i p d s x)
    (phaseBounds a d D) ?_ ?_ (formula k) (Term.safe_of_polynomial (formula_polynomial k) _)
  · intro x
    cases x with
    | base b => exact (base_sound i D guard b).1
    | poly f => exact hornerJet_smooth (((smooth_input D.toSet).mul (smooth_input _)).mul
        (smooth_input _)) (p f) 0 (d f)
  · intro x s hs
    cases x with
    | base b => exact traceBounds_mem i D guard b hs
    | poly f =>
      have h := in_input hs
      exact hornerJet_mem (hm f) ((h.mul h).mul h) 0 (d f)

/-- Interpret the nine series as the fields of PolynomialForm.fromTable. -/
def fieldOf (p : Polys) : Fin 9 → ℝ[X] :=
  ![p.eb,p.bb,p.ew,p.bw,p.ww,p.hh,p.he,p.tb,p.tw]

noncomputable def physicalPhase (i : Fin 96) : Phase ℝ :=
  fun f => (fieldOf (table latticeModel (Gauss.node i)) f).coeff

theorem evalJet_physical (i : Fin 96) (d : Fin 9 → ℕ)
    (hd : ∀ f, (fieldOf (table latticeModel (Gauss.node i)) f).natDegree ≤ d f)
    (k : Fin 6) (s : ℝ) :
    (evalJet i (physicalPhase i) d k s).v =
      component (coefficients latticeModel s (Gauss.node i)) k := by
  have hv (f : Fin 9) : (phaseJet i (physicalPhase i) d s (.poly f)).v =
      (fieldOf (table latticeModel (Gauss.node i)) f).eval (s^3) := by
    change (hornerJet reals ((fieldOf (table latticeModel (Gauss.node i)) f).coeff)
      (zJet reals s) 0 (d f)).v = _
    rw [hornerJet_value,horner_eval _ _ (hd f)]
    congr 1
    change s*s*s = s^3
    ring
  have hb (b : Base) : (phaseJet i (physicalPhase i) d s (.base b)).v = actual i s b := by
    simp only [phaseJet,baseJet,Term.jet_val,source_val,base_correct]
  let m (x : Input) : ℝ := (phaseJet i (physicalPhase i) d s x).v
  have hBase (b : Base) : (trace b).scalar reals m = actual i s b := hb b
  have hPoly (f : Fin 9) : (value f).scalar reals m =
      (fieldOf (table latticeModel (Gauss.node i)) f).eval (s^3) := hv f
  have hr : actual i s (.src .radius) = s := rfl
  have hp : actual i s (.src .piValue) = Real.pi := rfl
  have hi : actual i s (.src .piInv) = Real.pi⁻¹ := rfl
  have ha : actual i s (.src .alpha) = latticeModel.alpha := rfl
  have hB : actual i s (.src .beta) = latticeModel.beta := rfl
  have hS : actual i s (.src .shift) = latticeModel.shift := rfl
  have hE : actual i s .edge = latticeModel.edgeTrace s := rfl
  have hD : actual i s .slope = latticeModel.edgeTraceSlope s := rfl
  have hL : actual i s .logRadius = Real.log s := rfl
  have hFour : (4 : Term Input).scalar reals m = 4 := by
    change ((4 : ℚ) : ℝ) = 4
    norm_num
  rw [recover,evalJet,Term.jet_val]
  change (formula k).scalar reals m = _
  fin_cases k <;>
    simp [formula,source,hBase,hPoly,hr,hp,hi,ha,hB,hS,hE,hD,hL,hFour,fieldOf,
      component,fromTable,mainRadial,div_eq_mul_inv] <;> ring_nf <;> simp

end Smale7.Fast.Profile.ProfileJets

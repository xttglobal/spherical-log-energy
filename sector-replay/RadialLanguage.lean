/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RadialRange

namespace Smale7.Fast.Profile.PhysicalCells
open LeanCert.Core Set Finset

/-- Real expressions for the finite radial model. Inverse and logarithm are
used only with a certified positive argument. -/
inductive Term (ι : Type) where
  | var (i : ι)
  | rat (x : ℚ)
  | add (a b : Term ι)
  | neg (a : Term ι)
  | mul (a b : Term ι)
  | inv (a : Term ι)
  | log (a : Term ι)

namespace Term
variable {ι α : Type}
instance : Add (Term ι) := ⟨add⟩
instance : Mul (Term ι) := ⟨mul⟩
instance : Neg (Term ι) := ⟨neg⟩
instance : Sub (Term ι) := ⟨fun a b => a+(-b)⟩
instance (n : ℕ) : OfNat (Term ι) n := ⟨rat n⟩

def scalar (A : Ops α) (m : ι → α) : Term ι → α
  | var i => m i
  | rat q => A.q q
  | add a b => A.add (a.scalar A m) (b.scalar A m)
  | neg a => A.neg (a.scalar A m)
  | mul a b => A.mul (a.scalar A m) (b.scalar A m)
  | inv a => A.inv (a.scalar A m)
  | log a => A.log (a.scalar A m)

def jet (A : Ops α) (m : ι → J α) : Term ι → J α
  | var i => m i
  | rat q => A.lift (A.q q)
  | add a b => A.plus (a.jet A m) (b.jet A m)
  | neg a => A.minus (a.jet A m)
  | mul a b => A.prod (a.jet A m) (b.jet A m)
  | inv a => A.recip (a.jet A m)
  | log a => A.logarithm (a.jet A m)

@[simp] theorem jet_val (A : Ops α) (m : ι → J α) (e : Term ι) :
    (e.jet A m).v = e.scalar A (fun i => (m i).v) := by
  induction e <;> simp_all [jet,scalar,Ops.lift,Ops.plus,Ops.minus,Ops.prod,Ops.recip,Ops.logarithm]

def safe (m : ι → IntervalRat) : Term ι → Bool
  | var _ | rat _ => true
  | add a b | mul a b => a.safe m && b.safe m
  | neg a => a.safe m
  | inv a | log a => a.safe m && decide (0<(a.scalar boxes m).lo)

def polynomial : Term ι → Bool
  | var _ | rat _ => true
  | add a b | mul a b => a.polynomial && b.polynomial
  | neg a => a.polynomial
  | inv _ | log _ => false

theorem safe_of_polynomial {e : Term ι} (h : e.polynomial=true) (m : ι → IntervalRat) : e.safe m=true := by
  induction e <;> simp_all [polynomial,safe]

/-- A single expression provides the physical value and normalized derivatives
and the enclosures for all four components on the specified real interval. -/
theorem sound {D : Set ℝ} (m : ι → ℝ → J ℝ) (b : ι → J IntervalRat)
    (reg : ∀ i, Smooth D (m i)) (encl : ∀ i t, t∈D → InJ (m i t) (b i))
    (e : Term ι) (safeE : e.safe (fun i => (b i).v)=true) :
    Smooth D (fun t => e.jet reals (fun i => m i t)) ∧
      ∀ t∈D, InJ (e.jet reals (fun i => m i t)) (e.jet boxes b) := by
  induction e with
  | var i => exact ⟨reg i,encl i⟩
  | rat q => exact ⟨smooth_lift _ _,fun _ _ => in_lift (IntervalRat.mem_singleton q)⟩
  | add a b' ha hb =>
    obtain ⟨sa,sb⟩ := Bool.and_eq_true_iff.mp safeE
    exact ⟨(ha sa).1.add (hb sb).1,fun t ht => ((ha sa).2 t ht).add ((hb sb).2 t ht)⟩
  | neg a ha => exact ⟨(ha safeE).1.neg,fun t ht => ((ha safeE).2 t ht).neg⟩
  | mul a b' ha hb =>
    obtain ⟨sa,sb⟩ := Bool.and_eq_true_iff.mp safeE
    exact ⟨(ha sa).1.mul (hb sb).1,fun t ht => ((ha sa).2 t ht).mul ((hb sb).2 t ht)⟩
  | inv a ha | log a ha =>
    obtain ⟨sa,sb⟩ := Bool.and_eq_true_iff.mp safeE
    have pos : 0<(a.jet boxes b).v.lo := by simpa only [jet_val] using of_decide_eq_true sb
    have nz (t) (ht : t∈D) : (a.jet reals (fun i => m i t)).v≠0 :=
      (lt_of_lt_of_le (show (0:ℝ)<((a.jet boxes b).v.lo:ℝ) by exact_mod_cast pos) ((ha sa).2 t ht).v.1).ne'
    first
    | exact ⟨(ha sa).1.inv nz,fun t ht => ((ha sa).2 t ht).inv pos⟩
    | exact ⟨(ha sa).1.log nz,fun t ht => ((ha sa).2 t ht).log pos⟩

/-- Sum in increasing finite index. -/
def sum : (n : ℕ) → (Fin n → Term ι) → Term ι
  | 0,_ => 0
  | n+1,f => sum n (fun i => f i.castSucc)+f (Fin.last n)

def pow (a : Term ι) : ℕ → Term ι
  | 0 => 1
  | n+1 => pow a n*a

@[simp] theorem scalar_sum (m : ι→ℝ) (n : ℕ) (f : Fin n → Term ι) :
    (sum n f).scalar reals m = ∑ i,(f i).scalar reals m := by
  induction n with
  | zero => simp [sum,scalar,reals]
  | succ n ih => change (sum n _).scalar reals m + _ = _; rw [ih,Fin.sum_univ_castSucc]

@[simp] theorem scalar_pow (m : ι→ℝ) (a : Term ι) (n : ℕ) :
    (pow a n).scalar reals m=(a.scalar reals m)^n := by
  induction n with
  | zero => simp [pow,scalar,reals]
  | succ n ih => change (pow a n).scalar reals m * _ = _; rw [ih,pow_succ]

theorem polynomial_sum (n : ℕ) (f : Fin n → Term ι) (h : ∀ i,(f i).polynomial=true) :
    (sum n f).polynomial=true := by
  induction n with
  | zero => rfl
  | succ n ih => exact Bool.and_eq_true_iff.mpr ⟨ih _ (fun i => h i.castSucc),h _⟩

theorem polynomial_pow (a : Term ι) (h : a.polynomial=true) (n : ℕ) :
    (pow a n).polynomial=true := by
  induction n with
  | zero => rfl
  | succ n ih => exact Bool.and_eq_true_iff.mpr ⟨ih,h⟩

end Term
end Smale7.Fast.Profile.PhysicalCells

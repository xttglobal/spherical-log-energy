/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Tactic
import LeanCert.Core.IntervalRat.Taylor

namespace Smale7.Fast.Profile.Param
open LeanCert.Core

abbrev Point := Fin 3 → ℝ

/-- The Hessian entries are ordinary second derivatives in the order of the
axes d, m, w. In particular, the diagonal is not divided by two. -/
@[ext] structure Jet (α : Type) where
  value : α
  grad : Fin 3 → α
  hess : Fin 3 → Fin 3 → α

namespace Jet
variable {α : Type}

def const (zero x : α) : Jet α := ⟨x, fun _ => zero, fun _ _ => zero⟩

def affine (zero x : α) (g : Fin 3 → α) : Jet α :=
  ⟨x, g, fun _ _ => zero⟩

def add [Add α] (x y : Jet α) : Jet α :=
  ⟨x.value + y.value, fun i => x.grad i + y.grad i, fun i j => x.hess i j + y.hess i j⟩

def sub [Sub α] (x y : Jet α) : Jet α :=
  ⟨x.value - y.value, fun i => x.grad i - y.grad i, fun i j => x.hess i j - y.hess i j⟩

def mul [Add α] [Mul α] (x y : Jet α) : Jet α :=
  ⟨x.value * y.value, fun i => x.grad i * y.value + x.value * y.grad i,
    fun i j => x.hess i j * y.value + x.value * y.hess i j +
      x.grad i * y.grad j + x.grad j * y.grad i⟩

def lift [Add α] [Mul α] (x : Jet α) (value first second : α) : Jet α :=
  ⟨value, fun i => first * x.grad i,
    fun i j => first * x.hess i j + second * x.grad i * x.grad j⟩

def Symmetric (x : Jet α) : Prop := ∀ i j, x.hess i j = x.hess j i

noncomputable def linear (g : Point) : Point →L[ℝ] ℝ :=
  ∑ i, g i • ContinuousLinearMap.proj i

@[simp] theorem linear_apply (g v : Point) : linear g v = ∑ i, g i * v i := by
  simp [linear, smul_eq_mul]

/-- The value field has the displayed Fréchet derivative, and every
coordinate of its gradient has the corresponding Hessian row as derivative. -/
def ValidAt (f : Point → Jet ℝ) (p : Point) : Prop :=
  HasFDerivAt (fun q => (f q).value) (linear (f p).grad) p ∧
    ∀ i, HasFDerivAt (fun q => (f q).grad i) (linear ((f p).hess i)) p

namespace ValidAt
variable {f g : Point → Jet ℝ} {p : Point}

theorem const (x : ℝ) : ValidAt (fun _ => Jet.const 0 x) p := by
  have hz : linear (fun _ => 0) = 0 := by ext v; simp
  exact ⟨hz ▸ hasFDerivAt_const x p, fun _ => hz ▸ hasFDerivAt_const (0 : ℝ) p⟩

theorem affine (c : ℝ) (v : Point) :
    ValidAt (fun q => Jet.affine 0 (linear v q + c) v) p := by
  refine ⟨(linear v).hasFDerivAt.add_const c, fun i => ?_⟩
  have hz : linear (fun _ => 0) = 0 := by ext b; simp
  exact hz ▸ hasFDerivAt_const (v i) p

theorem add (hf : ValidAt f p) (hg : ValidAt g p) :
    ValidAt (fun q => (f q).add (g q)) p := by
  constructor
  · refine (hf.1.add hg.1).congr_fderiv ?_
    ext v
    simp [Jet.add, ContinuousLinearMap.add_apply, add_mul, Finset.sum_add_distrib]
  · intro i
    refine ((hf.2 i).add (hg.2 i)).congr_fderiv ?_
    ext v
    simp [Jet.add, ContinuousLinearMap.add_apply, add_mul, Finset.sum_add_distrib]

theorem sub (hf : ValidAt f p) (hg : ValidAt g p) :
    ValidAt (fun q => (f q).sub (g q)) p := by
  constructor
  · refine (hf.1.sub hg.1).congr_fderiv ?_
    ext v
    simp [Jet.sub, ContinuousLinearMap.sub_apply, sub_mul, Finset.sum_sub_distrib]
  · intro i
    refine ((hf.2 i).sub (hg.2 i)).congr_fderiv ?_
    ext v
    simp [Jet.sub, ContinuousLinearMap.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem mul (hf : ValidAt f p) (hg : ValidAt g p) :
    ValidAt (fun q => (f q).mul (g q)) p := by
  constructor
  · refine (hf.1.mul hg.1).congr_fderiv ?_
    ext v
    simp only [Jet.mul, linear_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · intro i
    refine (((hf.2 i).mul hg.1).add (hf.1.mul (hg.2 i))).congr_fderiv ?_
    ext v
    simp only [Jet.mul, linear_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem lift (hf : ValidAt f p) {a a' a'' : ℝ → ℝ}
    (ha : HasDerivAt a (a' (f p).value) (f p).value)
    (hb : HasDerivAt a' (a'' (f p).value) (f p).value) :
    ValidAt (fun q => (f q).lift (a (f q).value) (a' (f q).value) (a'' (f q).value)) p := by
  constructor
  · refine (ha.comp_hasFDerivAt p hf.1).congr_fderiv ?_
    ext v
    simp only [Jet.lift, linear_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · intro i
    refine ((hb.comp_hasFDerivAt p hf.1).mul (hf.2 i)).congr_fderiv ?_
    ext v
    simp only [Jet.lift, Function.comp_apply, linear_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring

end ValidAt

scoped instance : Add IntervalRat := ⟨IntervalRat.add⟩
scoped instance : Sub IntervalRat := ⟨IntervalRat.sub⟩
scoped instance : Mul IntervalRat := ⟨IntervalRat.mul⟩

def Contains (X : Jet IntervalRat) (x : Jet ℝ) : Prop :=
  x.value ∈ X.value ∧ (∀ i, x.grad i ∈ X.grad i) ∧ (∀ i j, x.hess i j ∈ X.hess i j)

namespace Contains
variable {X Y : Jet IntervalRat} {x y : Jet ℝ}

theorem const {X : IntervalRat} {x : ℝ} (h : x ∈ X) :
    (Jet.const (IntervalRat.singleton 0) X).Contains (Jet.const 0 x) := by
  have hz : (0 : ℝ) ∈ IntervalRat.singleton 0 := by simpa using IntervalRat.mem_singleton 0
  exact ⟨h, fun _ => hz, fun _ _ => hz⟩

theorem affine {X : IntervalRat} {x : ℝ} {G : Fin 3 → IntervalRat} {g : Point}
    (h : x ∈ X) (hg : ∀ i, g i ∈ G i) :
    (Jet.affine (IntervalRat.singleton 0) X G).Contains (Jet.affine 0 x g) := by
  have hz : (0 : ℝ) ∈ IntervalRat.singleton 0 := by simpa using IntervalRat.mem_singleton 0
  exact ⟨h, hg, fun _ _ => hz⟩

theorem add (hx : X.Contains x) (hy : Y.Contains y) : (X.add Y).Contains (x.add y) :=
  ⟨IntervalRat.mem_add hx.1 hy.1, fun i => IntervalRat.mem_add (hx.2.1 i) (hy.2.1 i),
    fun i j => IntervalRat.mem_add (hx.2.2 i j) (hy.2.2 i j)⟩

theorem sub (hx : X.Contains x) (hy : Y.Contains y) : (X.sub Y).Contains (x.sub y) :=
  ⟨IntervalRat.mem_sub hx.1 hy.1, fun i => IntervalRat.mem_sub (hx.2.1 i) (hy.2.1 i),
    fun i j => IntervalRat.mem_sub (hx.2.2 i j) (hy.2.2 i j)⟩

theorem mul (hx : X.Contains x) (hy : Y.Contains y) : (X.mul Y).Contains (x.mul y) := by
  refine ⟨IntervalRat.mem_mul hx.1 hy.1, fun i => ?_, fun i j => ?_⟩
  · exact IntervalRat.mem_add (IntervalRat.mem_mul (hx.2.1 i) hy.1)
      (IntervalRat.mem_mul hx.1 (hy.2.1 i))
  · exact IntervalRat.mem_add (IntervalRat.mem_add
      (IntervalRat.mem_add (IntervalRat.mem_mul (hx.2.2 i j) hy.1)
        (IntervalRat.mem_mul hx.1 (hy.2.2 i j)))
      (IntervalRat.mem_mul (hx.2.1 i) (hy.2.1 j)))
      (IntervalRat.mem_mul (hx.2.1 j) (hy.2.1 i))

theorem lift (hx : X.Contains x) {V D H : IntervalRat} {v d h : ℝ}
    (hv : v ∈ V) (hd : d ∈ D) (hh : h ∈ H) :
    (X.lift V D H).Contains (x.lift v d h) :=
  ⟨hv, fun i => IntervalRat.mem_mul hd (hx.2.1 i), fun i j =>
    IntervalRat.mem_add (IntervalRat.mem_mul hd (hx.2.2 i j))
      (IntervalRat.mem_mul (IntervalRat.mem_mul hh (hx.2.1 i)) (hx.2.1 j))⟩

end Contains

def hull (X Y : Jet IntervalRat) : Jet IntervalRat :=
  ⟨X.value.hull Y.value, fun i => (X.grad i).hull (Y.grad i),
    fun i j => (X.hess i j).hull (Y.hess i j)⟩

theorem contains_hull_left {X Y : Jet IntervalRat} {x : Jet ℝ} (hx : X.Contains x) :
    (X.hull Y).Contains x :=
  ⟨IntervalRat.mem_hull_left hx.1, fun i => IntervalRat.mem_hull_left (hx.2.1 i),
    fun i j => IntervalRat.mem_hull_left (hx.2.2 i j)⟩

theorem contains_hull_right {X Y : Jet IntervalRat} {x : Jet ℝ} (hy : Y.Contains x) :
    (X.hull Y).Contains x :=
  ⟨IntervalRat.mem_hull_right hy.1, fun i => IntervalRat.mem_hull_right (hy.2.1 i),
    fun i j => IntervalRat.mem_hull_right (hy.2.2 i j)⟩

end Jet
end Smale7.Fast.Profile.Param

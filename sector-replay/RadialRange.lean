/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RadialJet
import LeanCert.Core.IntervalRat.Taylor

namespace Smale7.Fast.Profile.PhysicalCells
open LeanCert.Core

/-- Outward rounding after nonlinear operations bounds rational growth in the
seven evaluations while retaining sixty binary fractional digits. -/
def denominator : ℚ := 1152921504606846976
theorem denominator_pos : 0<denominator := by decide

def down (q : ℚ) : ℚ := (⌊q*denominator⌋ : ℤ)/denominator
def up (q : ℚ) : ℚ := (⌈q*denominator⌉ : ℤ)/denominator
theorem down_le (q : ℚ) : down q≤q := (div_le_iff₀ denominator_pos).mpr (Int.floor_le _)
theorem le_up (q : ℚ) : q≤up q := (le_div_iff₀ denominator_pos).mpr (Int.le_ceil _)

def roundBox (b : IntervalRat) : IntervalRat :=
  ⟨down b.lo,up b.hi,(down_le _).trans (b.le.trans (le_up _))⟩
theorem mem_roundBox {b : IntervalRat} {x : ℝ} (hx : x∈b) : x∈roundBox b :=
  ⟨((Rat.cast_le (K:=ℝ)).mpr (down_le _)).trans hx.1,hx.2.trans ((Rat.cast_le (K:=ℝ)).mpr (le_up _))⟩

def inverseBox (b : IntervalRat) : IntervalRat :=
  if h : 0<b.lo then roundBox ⟨b.hi⁻¹,b.lo⁻¹,inv_anti₀ h b.le⟩ else default

def boxes : Ops IntervalRat :=
  ⟨IntervalRat.singleton,IntervalRat.add,IntervalRat.neg,
   fun a b => roundBox (IntervalRat.mul a b), inverseBox, fun a => roundBox (IntervalRat.logComputable a 10)⟩

theorem mem_badd {a b : IntervalRat} {x y : ℝ} (hx : x∈a) (hy : y∈b) : x+y∈boxes.add a b :=
  IntervalRat.mem_add hx hy

theorem mem_bneg {a : IntervalRat} {x : ℝ} (hx : x∈a) : -x∈boxes.neg a := IntervalRat.mem_neg hx

theorem mem_bmul {a b : IntervalRat} {x y : ℝ} (hx : x∈a) (hy : y∈b) : x*y∈boxes.mul a b :=
  mem_roundBox (IntervalRat.mem_mul hx hy)

theorem mem_binv {a : IntervalRat} {x : ℝ} (hx : x∈a) (pos : 0<a.lo) : x⁻¹∈boxes.inv a := by
  change x⁻¹∈inverseBox a
  rw [inverseBox,dif_pos pos]
  apply mem_roundBox
  have hl : 0<(a.lo:ℝ) := by exact_mod_cast pos
  exact ⟨by simpa using inv_anti₀ (hl.trans_le hx.1) hx.2,by simpa using inv_anti₀ hl hx.1⟩

theorem mem_blog {a : IntervalRat} {x : ℝ} (hx : x∈a) (pos : 0<a.lo) : Real.log x∈boxes.log a :=
  mem_roundBox (IntervalRat.mem_logComputable hx pos 10)

structure InJ (x : J ℝ) (a : J IntervalRat) : Prop where
  v : x.v∈a.v
  d : x.d∈a.d
  h : x.h∈a.h
  k : x.k∈a.k

theorem in_lift {x : ℝ} {a : IntervalRat} (hx : x∈a) : InJ (reals.lift x) (boxes.lift a) :=
  ⟨hx,IntervalRat.mem_singleton 0,IntervalRat.mem_singleton 0,IntervalRat.mem_singleton 0⟩

theorem in_input {x : ℝ} {a : IntervalRat} (hx : x∈a) : InJ (reals.input x) (boxes.input a) :=
  ⟨hx,IntervalRat.mem_singleton 1,IntervalRat.mem_singleton 0,IntervalRat.mem_singleton 0⟩

namespace InJ
variable {x y : J ℝ} {a b : J IntervalRat}
theorem add (hx : InJ x a) (hy : InJ y b) : InJ (reals.plus x y) (boxes.plus a b) :=
  ⟨mem_badd hx.v hy.v,mem_badd hx.d hy.d,mem_badd hx.h hy.h,mem_badd hx.k hy.k⟩
theorem neg (hx : InJ x a) : InJ (reals.minus x) (boxes.minus a) :=
  ⟨mem_bneg hx.v,mem_bneg hx.d,mem_bneg hx.h,mem_bneg hx.k⟩
theorem mul (hx : InJ x a) (hy : InJ y b) : InJ (reals.prod x y) (boxes.prod a b) :=
  ⟨mem_bmul hx.v hy.v,mem_badd (mem_bmul hx.d hy.v) (mem_bmul hx.v hy.d),
   mem_badd (mem_bmul hx.h hy.v) (mem_badd (mem_bmul hx.d hy.d) (mem_bmul hx.v hy.h)),
   mem_badd (mem_bmul hx.k hy.v) (mem_badd (mem_bmul hx.h hy.d)
     (mem_badd (mem_bmul hx.d hy.h) (mem_bmul hx.v hy.k)))⟩

theorem inv (hx : InJ x a) (hp : 0<a.v.lo) : InJ (reals.recip x) (boxes.recip a) := by
  have z := mem_binv hx.v hp
  have d := mem_bneg (mem_bmul z (mem_bmul hx.d z))
  have h := mem_bneg (mem_bmul z (mem_badd (mem_bmul hx.h z) (mem_bmul hx.d d)))
  exact ⟨z,d,h,mem_bneg (mem_bmul z (mem_badd (mem_bmul hx.k z) (mem_badd (mem_bmul hx.h d) (mem_bmul hx.d h))))⟩

theorem log (hx : InJ x a) (hp : 0<a.v.lo) : InJ (reals.logarithm x) (boxes.logarithm a) := by
  have z := hx.inv hp
  exact ⟨mem_blog hx.v hp,mem_bmul hx.d z.v,
    mem_badd (mem_bmul hx.h z.v) (mem_bmul (IntervalRat.mem_singleton (1/2)) (mem_bmul hx.d z.d)),
    mem_badd (mem_bmul hx.k z.v) (mem_badd (mem_bmul (IntervalRat.mem_singleton (2/3)) (mem_bmul hx.h z.d))
      (mem_bmul (IntervalRat.mem_singleton (1/3)) (mem_bmul hx.d z.h)))⟩
end InJ
end Smale7.Fast.Profile.PhysicalCells

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RadialParamJet
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

noncomputable section
namespace Smale7.Fast.Profile.Param
open LeanCert.Core Real Filter
open scoped Topology Jet

abbrev unit (i : Fin 3) : Point := Pi.single i 1

def angle (u : ℝ) (p : Point) : ℝ := p 1 + p 2 * u

def radius (u : ℝ) (p : Point) : ℝ := (p 0 / cos (angle u p)) ^ 2

def widthJet (p : Point) : Jet ℝ := Jet.affine 0 (p 2) (unit 2)

private def offsetJet (p : Point) : Jet ℝ := Jet.affine 0 (p 0) (unit 0)

private def angleJet (u : ℝ) (p : Point) : Jet ℝ := Jet.affine 0 (angle u p) ![0,1,u]

private theorem coord_valid (i : Fin 3) (p : Point) :
    Jet.ValidAt (fun q => Jet.affine 0 (q i) (unit i)) p := by
  have e (q : Point) : Jet.linear (unit i) q + 0 = q i := by
    simp [Pi.single_apply, ite_mul]
  simpa only [e] using (Jet.ValidAt.affine (p := p) 0 (unit i))

theorem width_valid (p : Point) : Jet.ValidAt widthJet p := coord_valid 2 p

private theorem angle_valid (u : ℝ) (p : Point) : Jet.ValidAt (angleJet u) p := by
  have e (q : Point) : Jet.linear ![0,1,u] q + 0 = angle u q := by
    simp [Fin.sum_univ_three, angle, mul_comm]
  change Jet.ValidAt (fun q => Jet.affine 0 (angle u q) ![0,1,u]) p
  simpa only [e] using (Jet.ValidAt.affine (p := p) 0 ![0,1,u])

/-- Closed-form tangent jet by lifting tan through the affine node angle. -/
def tangentFormula [Add α] [Mul α] (sq : α → α) (zero one two u t : α) : Jet α :=
  let first := one + sq t
  (Jet.affine zero zero ![zero,one,u]).lift t first (two * t * first)

def tangentJet (u : ℝ) (p : Point) : Jet ℝ :=
  tangentFormula (fun x : ℝ => x^2) 0 1 2 u (tan (angle u p))

private theorem tan_first {x : ℝ} (hx : cos x ≠ 0) :
    HasDerivAt tan (1 + tan x ^ 2) x := by
  rw [← inv_inv (1 + tan x^2), inv_one_add_tan_sq hx, ← one_div]
  exact hasDerivAt_tan hx

private theorem tan_second {x : ℝ} (hx : cos x ≠ 0) :
    HasDerivAt (fun r => 1 + tan r ^ 2) (2 * tan x * (1 + tan x ^ 2)) x := by
  apply (((tan_first hx).pow 2).const_add 1).congr_deriv
  norm_num

theorem tangent_valid (u : ℝ) (p : Point) (hc : cos (angle u p) ≠ 0) :
    Jet.ValidAt (tangentJet u) p := by
  exact (angle_valid u p).lift (a := tan) (a' := fun x => 1 + tan x ^ 2)
    (a'' := fun x => 2 * tan x * (1 + tan x ^ 2)) (tan_first hc) (tan_second hc)

/-- The radius formulas in terms of the slice radius, reciprocal offset,
tangent, and fixed Gauss phase. -/
def radiusFormula [Add α] [Mul α] (sq : α → α) (one two three u s id t : α) : Jet α :=
  let sd := two * s * id
  let st := two * s * t
  let sdt := two * sd * t
  let stt := two * s * (one + three * sq t)
  ⟨s, ![sd,st,st*u],
    ![![two*s*sq id,sdt,sdt*u], ![sdt,stt,stt*u], ![sdt*u,stt*u,stt*sq u]]⟩

def radiusJet (u : ℝ) (p : Point) : Jet ℝ :=
  radiusFormula (fun x : ℝ => x^2) 1 2 3 u (radius u p) (p 0)⁻¹ (tan (angle u p))

private def secSq (x : ℝ) : ℝ := 1 + tan x ^ 2
private def secSqFirst (x : ℝ) : ℝ := 2 * tan x * secSq x
private def secSqSecond (x : ℝ) : ℝ := 2 * secSq x * (1 + 3 * tan x ^ 2)

private theorem secSq_second {x : ℝ} (hx : cos x ≠ 0) :
    HasDerivAt secSqFirst (secSqSecond x) x := by
  apply (((tan_first hx).const_mul 2).mul (tan_second hx)).congr_deriv
  dsimp [secSqSecond, secSq]
  ring

private def radiusProduct (u : ℝ) (p : Point) : Jet ℝ :=
  let x := offsetJet p
  let a := angleJet u p
  (x.mul x).mul (a.lift (secSq a.value) (secSqFirst a.value) (secSqSecond a.value))

private theorem radius_identity (u : ℝ) (p : Point) (hc : cos (angle u p) ≠ 0) :
    radius u p = p 0 ^ 2 * secSq (angle u p) := by
  rw [radius, div_pow, div_eq_mul_inv, secSq, ← inv_one_add_tan_sq hc, inv_inv]

private theorem radiusProduct_eq (u : ℝ) (p : Point)
    (hd : p 0 ≠ 0) (hc : cos (angle u p) ≠ 0) :
    radiusProduct u p = radiusJet u p := by
  apply Jet.ext
  · simp [radiusProduct, radiusJet, radiusFormula, Jet.mul, Jet.lift,
      offsetJet, angleJet, Jet.affine, radius_identity u p hc, pow_two]
  · funext i
    fin_cases i <;>
      simp [radiusProduct, radiusJet, radiusFormula, Jet.mul, Jet.lift, offsetJet,
        angleJet, Jet.affine, Pi.single_apply, radius_identity u p hc, secSqFirst,
        secSq] <;> field_simp <;> ring
  · funext i j
    fin_cases i <;> fin_cases j <;>
      simp [radiusProduct, radiusJet, radiusFormula, Jet.mul, Jet.lift, offsetJet,
        angleJet, Jet.affine, Pi.single_apply, radius_identity u p hc, secSqFirst,
        secSqSecond, secSq] <;> field_simp <;> ring

theorem radius_valid (u : ℝ) (p : Point) (hd : p 0 ≠ 0) (hc : cos (angle u p) ≠ 0) :
    Jet.ValidAt (radiusJet u) p := by
  have htan := (angle_valid u p).lift (a := secSq) (a' := secSqFirst)
    (a'' := secSqSecond) (tan_second hc) (secSq_second hc)
  have hx : Jet.ValidAt offsetJet p := coord_valid 0 p
  have hprod : Jet.ValidAt (radiusProduct u) p := (hx.mul hx).mul htan
  have hdc : ContinuousAt (fun q : Point => q 0) p := (continuous_apply 0).continuousAt
  have hcc : ContinuousAt (fun q => cos (angle u q)) p :=
    continuous_cos.continuousAt.comp (angle_valid u p).1.continuousAt
  have e : radiusJet u =ᶠ[𝓝 p] radiusProduct u := by
    filter_upwards [hdc.eventually_ne hd, hcc.eventually_ne hc] with q hq jq
    exact (radiusProduct_eq u q hq jq).symm
  have hp := e.eq_of_nhds
  refine ⟨?_, fun i => ?_⟩
  · rw [hp]
    exact hprod.1.congr_of_eventuallyEq (e.fun_comp Jet.value)
  · rw [hp]
    exact (hprod.2 i).congr_of_eventuallyEq (e.fun_comp fun j => j.grad i)

end Smale7.Fast.Profile.Param

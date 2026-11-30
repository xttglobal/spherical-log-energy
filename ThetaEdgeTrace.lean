/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LatticeSector
import CosineTail

noncomputable section
namespace SphericalLogEnergy.Sector
open Triangular Real Function

def thetaSineProduct (v : ℂ) : ℂ :=
  ∏' n : ℕ, ((1-(nome:ℂ)^(n+1))^2+4*(nome:ℂ)^(n+1)*v^2)

def edgePrefactor : ℂ := 2*Periodic.qParam 24 tau^2

private theorem twists_multipliable (w : ℂ) :
    Multipliable (fun n : ℕ => 1+(-(nome:ℂ)^(n+1))*w) := by
  apply multipliable_one_add_of_summable
  have h := (summable_nat_add_iff (f := fun n => ‖nome‖^n) 1).mpr
    (summable_geometric_of_lt_one (norm_nonneg _) norm_nome_lt_one)
  simpa only [norm_mul,norm_neg,norm_pow,Complex.norm_real] using h.mul_right ‖w‖

private theorem paired_factor (b t : ℂ) :
    (1+(-b)*Complex.exp (2*t*Complex.I))*(1+(-b)*Complex.exp (-(2*t*Complex.I))) =
    (1-b)^2+4*b*Complex.sin t^2 := by
  have h₁ : Complex.exp (2*t*Complex.I)*Complex.exp (-(2*t*Complex.I)) = 1 := by
    rw [← Complex.exp_add]; simp
  have h₂ : Complex.exp (2*t*Complex.I)+Complex.exp (-(2*t*Complex.I)) =
      2*(1-2*Complex.sin t^2) := by
    rw [← Complex.cos_two_mul_eq_one_sub,Complex.two_cos,neg_mul]
  linear_combination b^2*h₁-b*h₂

/-- The full Jacobi product is a function of the single variable sin(πz/a). -/
theorem thetaRatio_product (z : ℂ) :
    let v := Complex.sin (((π/spacing:ℝ):ℂ)*z)
    thetaRatio z = edgePrefactor*v*thetaSineProduct v := by
  let t := ((π/spacing:ℝ):ℂ)*z
  let p := Complex.exp (2*t*Complex.I)
  let q := Complex.exp (-(2*t*Complex.I))
  have hp : (((2*π/spacing:ℝ):ℂ)*Complex.I)*z = 2*t*Complex.I := by dsimp [t]; push_cast; ring
  have hq : (-((2*π/spacing:ℝ):ℂ)*Complex.I)*z = -(2*t*Complex.I) := by rw [← hp]; ring
  change Complex.sin t*(edgePrefactor*twist _*twist _) = _
  rw [hp,hq]
  change Complex.sin t*(edgePrefactor*twist p*twist q) = edgePrefactor*Complex.sin t*thetaSineProduct _
  rw [show Complex.sin t*(edgePrefactor*twist p*twist q) = edgePrefactor*Complex.sin t*(twist p*twist q) by ring]
  congr 1
  rw [twist,twist,← (twists_multipliable p).tprod_mul (twists_multipliable q)]
  exact tprod_congr (fun n => paired_factor _ _)

def edgePoint (r : ℝ) : ℂ :=
  if inradius ≤ r then ⟨inradius,sqrt (r^2-inradius^2)⟩
  else ((inradius-sqrt (inradius^2-r^2):ℝ):ℂ)

def edgeCosine (s : ℝ) : ℂ := cosineSum (((π/spacing)^2*(s-inradius^2):ℝ):ℂ)
def edgeProduct (s : ℝ) := edgeCosine s*thetaSineProduct (edgeCosine s)

private theorem kappa_half : (π/spacing)*inradius = π/2 := by
  have hs : spacing ≠ 0 := by unfold spacing; positivity
  unfold inradius
  field_simp

theorem sin_edgePoint {r : ℝ} (hr : 0 ≤ r) :
    Complex.sin (((π/spacing:ℝ):ℂ)*edgePoint r) = edgeCosine (r^2) := by
  have hd : 0 < inradius := by unfold inradius spacing; positivity
  let k := π/spacing
  by_cases h : inradius ≤ r
  · let y := sqrt (r^2-inradius^2)
    have hy : y^2 = r^2-inradius^2 := Real.sq_sqrt (by nlinarith)
    have hp : (k:ℂ)*edgePoint r = ((π/2:ℝ):ℂ)+((k*y:ℝ):ℂ)*Complex.I := by
      apply Complex.ext <;> simp [edgePoint,h,Complex.mul_re,Complex.mul_im,kappa_half,k,y]
    rw [hp,Complex.sin_add,← Complex.ofReal_sin,← Complex.ofReal_cos,sin_pi_div_two,cos_pi_div_two,
      Complex.cos_mul_I,Complex.ofReal_one,Complex.ofReal_zero,one_mul,zero_mul,add_zero,
      ← cosineSum_sq]
    unfold edgeCosine
    congr 1
    rw [← Complex.ofReal_pow,mul_pow,hy]
  · let y := sqrt (inradius^2-r^2)
    have hy : y^2 = inradius^2-r^2 := Real.sq_sqrt (by nlinarith [lt_of_not_ge h])
    have hp : (k:ℂ)*edgePoint r = ((π/2-k*y:ℝ):ℂ) := by
      rw [edgePoint,if_neg h,← Complex.ofReal_mul]
      congr 1
      rw [mul_sub,kappa_half]
    rw [hp,← Complex.ofReal_sin,sin_pi_div_two_sub,Complex.ofReal_cos,← Complex.cosh_mul_I,
      ← cosineSum_sq]
    unfold edgeCosine
    congr 1
    rw [mul_pow,Complex.I_sq,← Complex.ofReal_pow,mul_pow,hy]
    dsimp only [k]
    push_cast
    ring

private theorem edge_background (z : ℂ) : thetaPotential z = -log ‖thetaRatio z‖+π*z.im^2 := by
  have hs : spacing ≠ 0 := by unfold spacing; positivity
  have ht : tau.im ≠ 0 := by unfold tau; dsimp; positivity
  unfold thetaPotential
  congr 1
  rw [div_pow]
  field_simp
  nlinarith [area_one]

/-- The continued physical trace has the same product formula on both sides of the inradius. -/
theorem edgeTrace_product {r : ℝ} (hr : 0 ≤ r) :
    edgeTrace r = -log ‖edgePrefactor*edgeProduct (r^2)‖+π*(r^2-inradius^2)-vertexValue := by
  have ht := thetaRatio_product (edgePoint r)
  dsimp only at ht
  rw [sin_edgePoint hr,mul_assoc] at ht
  change thetaRatio (edgePoint r) = edgePrefactor*edgeProduct (r^2) at ht
  rw [← ht]
  by_cases hd : inradius ≤ r
  · have hpos : 0 ≤ r^2-inradius^2 := by
      have hi : 0 < inradius := by unfold inradius spacing; positivity
      nlinarith
    simp [edgeTrace,hd,referenceEdge,edgePoint,edge_background,Real.sq_sqrt hpos]
  · simp [edgeTrace,hd,edgePoint,edge_background]; ring

end SphericalLogEnergy.Sector

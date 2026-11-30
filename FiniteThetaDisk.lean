/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FiniteCosineDisk
import SectorNode

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Finset Polynomial

def finiteThetaC (z : ℂ) := ∑ k ∈ range 9,(thetaPolynomial.coeff k:ℂ)*z^k
def finiteThetaDerivC (z : ℂ) := ∑ j ∈ range 8,((j+1:ℕ):ℂ)*(thetaPolynomial.coeff (j+1):ℂ)*z^j
def finiteCosineDerivC (s : ℂ) :=
  ∑ j ∈ range 12,((j+1:ℕ):ℂ)*(edgeCosineCoeff (j+1):ℂ)*(s-(inradius^2:ℝ))^j

theorem finiteThetaC_real (x : ℝ) : finiteThetaC (x:ℂ) = (thetaPolynomial.eval x:ℝ) := by
  rw [thetaPolynomial.eval_eq_sum_range' (n:=9) (by have := thetaPolynomial_degree; omega)]
  simp [finiteThetaC]

theorem finiteThetaDerivC_real (x : ℝ) :
    finiteThetaDerivC (x:ℂ) = (thetaPolynomial.derivative.eval x:ℝ) := by
  have hd := natDegree_derivative_le thetaPolynomial
  rw [thetaPolynomial.derivative.eval_eq_sum_range' (n:=8) (by have := thetaPolynomial_degree; omega)]
  simp only [finiteThetaDerivC,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,coeff_derivative,
    Complex.ofReal_natCast]
  apply sum_congr rfl; intro i _; push_cast; ring

theorem finiteCosineDerivC_real (s : ℝ) :
    finiteCosineDerivC (s:ℂ) = (cosinePolynomial.derivative.eval (s-inradius^2):ℝ) := by
  have hd := natDegree_derivative_le cosinePolynomial
  rw [cosinePolynomial.derivative.eval_eq_sum_range' (n:=12) (by have := cosinePolynomial_degree; omega)]
  simp only [finiteCosineDerivC,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,coeff_derivative,
    Complex.ofReal_sub,Complex.ofReal_natCast]
  apply sum_congr rfl; intro i hi
  rw [cosinePolynomial_coeff,if_pos (show i+1<13 by have := mem_range.mp hi; omega)]
  push_cast; ring

private def bound (b : Archive.Endpoints) := max |b.lo| |b.hi|

private theorem abs_bound {b : Archive.Endpoints} {x : ℝ} (h : b.contains x) : |x| ≤ (bound b:ℝ) := by
  unfold bound; push_cast
  have hl := neg_abs_le (b.lo:ℝ)
  have hu := le_abs_self (b.hi:ℝ)
  obtain ⟨l,u⟩ := h
  exact abs_le.mpr ⟨by linarith [le_max_left |(b.lo:ℝ)| |(b.hi:ℝ)|],by linarith [le_max_right |(b.lo:ℝ)| |(b.hi:ℝ)|]⟩

private theorem majorants :
    1 ≤ Archive.scBounds[0]!.lo ∧ Archive.scBounds[0]!.hi ≤ 1.1 ∧
    ∑ k ∈ range 8,bound Archive.scBounds[k+1]!*(5:ℚ)^(k+1) ≤ 0.1 ∧
    ∑ k ∈ range 8,((k+1:ℕ):ℚ)*bound Archive.scBounds[k+1]!*(5:ℚ)^k ≤ 0.025 ∧
    ∑ k ∈ range 12,((k+1:ℕ):ℚ)*bound Archive.ccBounds[k+1]!*(0.78:ℚ)^k ≤ 12 := by decide +kernel

private theorem bound_nonneg (b : Archive.Endpoints) : (0:ℝ)≤(bound b:ℝ) := by
  exact_mod_cast ((abs_nonneg b.lo).trans (le_max_left _ _) : 0≤bound b)

theorem finiteThetaC_bound {z : ℂ} (hz : ‖z‖ ≤ 5) : 0.9 ≤ (finiteThetaC z).re ∧ ‖finiteThetaC z‖ ≤ 1.2 := by
  obtain ⟨hl,hh,hs,_⟩ := majorants
  have hhCast := (Rat.cast_le (K:=ℝ)).mpr hh
  have hsCast := (Rat.cast_le (K:=ℝ)).mpr hs
  push_cast at hhCast hsCast
  norm_num at hhCast hsCast
  have hx := edge_theta_enclosed (0:Fin 9)
  have h₀ : (1:ℝ) ≤ thetaPolynomial.coeff 0 := (by exact_mod_cast hl : (1:ℝ)≤(Archive.scBounds[0]!.lo:ℝ)).trans hx.1
  have h₁ : thetaPolynomial.coeff 0 ≤ (1.1:ℝ) := hx.2.trans (by convert hhCast using 1 <;> norm_num)
  let H := ∑ k ∈ range 8,(thetaPolynomial.coeff (k+1):ℂ)*z^(k+1)
  have h : ‖H‖ ≤ 0.1 := by
    apply (norm_sum_le ..).trans
    apply le_trans (sum_le_sum (g:=fun k => (bound Archive.scBounds[k+1]!:ℝ)*(5:ℝ)^(k+1)) ?_) (by convert hsCast using 1 <;> norm_num)
    intro i hi; rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (abs_bound (edge_theta_enclosed ⟨i+1,by have := mem_range.mp hi; omega⟩))
      (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity) (by unfold bound; positivity)
  have he : finiteThetaC z = H+(thetaPolynomial.coeff 0:ℂ) := by
    unfold finiteThetaC; rw [sum_range_succ']; simp only [pow_zero,mul_one]; rfl
  rw [he,Complex.add_re,Complex.ofReal_re]
  have hR := abs_le.mp ((Complex.abs_re_le_norm H).trans h)
  refine ⟨by linarith [hR.1],(norm_add_le ..).trans ?_⟩
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤thetaPolynomial.coeff 0)]
  linarith

theorem finiteThetaDerivC_bound {z : ℂ} (hz : ‖z‖≤5) : ‖finiteThetaDerivC z‖ ≤ 0.025 := by
  have hCast := (Rat.cast_le (K:=ℝ)).mpr majorants.2.2.2.1
  push_cast at hCast
  norm_num at hCast
  apply (norm_sum_le ..).trans
  apply le_trans (sum_le_sum (g:=fun k => ((k+1:ℕ):ℝ)*(bound Archive.scBounds[k+1]!:ℝ)*(5:ℝ)^k) ?_)
    (by convert hCast using 1 <;> norm_num)
  intro i hi; rw [norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,norm_pow]
  have hb := abs_bound (edge_theta_enclosed ⟨i+1,by have := mem_range.mp hi; omega⟩)
  gcongr
  exact mul_nonneg (Nat.cast_nonneg _) (bound_nonneg _)

theorem finiteCosineDerivC_bound {s : ℂ} (hs : ‖s‖ ≤ 0.49) : ‖finiteCosineDerivC s‖ ≤ 12 := by
  have hCast := (Rat.cast_le (K:=ℝ)).mpr majorants.2.2.2.2
  push_cast at hCast
  norm_num at hCast
  have hh := geometric_constants_enclosed.2.1
  norm_num [Archive.Endpoints.contains,Archive.d2Bounds] at hh
  have hz : ‖s-(inradius^2:ℝ)‖ ≤ 0.78 := by
    apply (norm_sub_le ..).trans
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    linarith [hh.2]
  apply (norm_sum_le ..).trans
  apply le_trans (sum_le_sum (g:=fun k => ((k+1:ℕ):ℝ)*(bound Archive.ccBounds[k+1]!:ℝ)*(0.78:ℝ)^k) ?_)
    (by convert hCast using 1 <;> norm_num)
  intro i hi; rw [norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,norm_pow]
  have hb := abs_bound (edge_cosine_enclosed ⟨i+1,by have := mem_range.mp hi; omega⟩)
  gcongr
  exact mul_nonneg (Nat.cast_nonneg _) (bound_nonneg _)

end SphericalLogEnergy.Sector

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ThetaEdgeTrace
import SectorNome
import CosineDerivative
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Summable

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Triangular Finset

def thetaDeviation (n : ℕ) (v : ℂ) :=
  let a := (nome:ℂ)^(n+1)
  a*(-2+a+4*v^2)

def thetaLogTail (v : ℂ) := ∑' n : ℕ, Complex.log (1+thetaDeviation (n+8) v)

theorem edge_nome_small : ‖(nome:ℂ)‖ ≤ 0.00434 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
  have h := nome_interval
  norm_num [nomeLo,nomeHi] at h
  constructor <;> linarith [h.1,h.2]

private theorem deviation_bound {v : ℂ} (hv : ‖v‖ ≤ 2.25) (n : ℕ) :
    ‖thetaDeviation n v‖ ≤ 24*(0.00434:ℝ)^(n+1) := by
  let a := (nome:ℂ)^(n+1)
  have ha : ‖a‖ ≤ (0.00434:ℝ)^(n+1) := by
    dsimp [a]; rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) edge_nome_small _
  have ha' := ha.trans (pow_le_one₀ (by norm_num) (by norm_num))
  have h₂ := norm_add_le (-2:ℂ) a
  have h₃ := norm_add_le (-2+a) (4*v^2)
  norm_num [norm_mul,norm_pow] at h₂ h₃
  have h₄ := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hv
  have h : ‖-2+a+4*v^2‖ ≤ 24 := by linarith
  change ‖a*(-2+a+4*v^2)‖ ≤ _
  rw [norm_mul,mul_comm (24:ℝ)]
  exact mul_le_mul ha h (norm_nonneg _) (by positivity)

theorem thetaDeviation_small {v : ℂ} (hv : ‖v‖ ≤ 2.25) (n : ℕ) :
    ‖thetaDeviation n v‖ ≤ 1/2 := by
  apply (deviation_bound hv n).trans
  rw [pow_succ]
  have h := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 0.00434) (by norm_num : (0.00434:ℝ) ≤ 1) (n:=n)
  linarith

theorem theta_factor_ne_zero {v : ℂ} (hv : ‖v‖ ≤ 2.25) (n : ℕ) : 1+thetaDeviation n v ≠ 0 := by
  intro hz
  have hh : thetaDeviation n v = -1 := by linear_combination hz
  have h := thetaDeviation_small hv n
  norm_num [hh] at h

theorem thetaLogTail_term_majorant {v : ℂ} (hv : ‖v‖ ≤ 2.25) (n : ℕ) :
    ‖Complex.log (1+thetaDeviation (n+8) v)‖ ≤
      (36*(0.00434:ℝ)^9)*(0.00434:ℝ)^n := by
  apply (Complex.norm_log_one_add_half_le_self (thetaDeviation_small hv _)).trans
  apply (mul_le_mul_of_nonneg_left (deviation_bound hv _) (by norm_num : (0:ℝ)≤3/2)).trans_eq
  rw [show n+8+1=9+n by omega,pow_add]; ring

theorem thetaLogTail_majorant_sum :
    HasSum (fun n : ℕ => (36*(0.00434:ℝ)^9)*(0.00434:ℝ)^n) ((36*(0.00434:ℝ)^9)*(1-0.00434)⁻¹) :=
  (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

theorem thetaLogTail_bound {v : ℂ} (hv : ‖v‖ ≤ 2.25) : ‖thetaLogTail v‖ ≤ 21/10^21 := by
  have hs := Summable.of_norm_bounded thetaLogTail_majorant_sum.summable (thetaLogTail_term_majorant hv)
  exact (hs.hasSum.norm_le_of_bounded thetaLogTail_majorant_sum (thetaLogTail_term_majorant hv)).trans (by norm_num)

private theorem edge_factors_product (v : ℂ) :
    thetaSineProduct v=∏' n : ℕ, (1+thetaDeviation n v) := by
  unfold thetaSineProduct
  apply tprod_congr
  intro i
  unfold thetaDeviation
  ring

private theorem edge_factors_tail {v : ℂ} (hv : ‖v‖≤2.25) :
    Complex.exp (thetaLogTail v)=∏' n : ℕ, (1+thetaDeviation (n+8) v) := by
  apply Complex.cexp_tsum_eq_tprod (f:=fun n : ℕ => 1+thetaDeviation (n+8) v)
  · exact fun n => theta_factor_ne_zero hv (n+8)
  · exact Summable.of_norm_bounded thetaLogTail_majorant_sum.summable (thetaLogTail_term_majorant hv)

/-- The first eight factors of the Jacobi product leave the exponential of a
uniformly small logarithm on the cosine disk. -/
theorem theta_product_eight {v : ℂ} (hv : ‖v‖ ≤ 2.25) :
    thetaSineProduct v = (∏ n ∈ range 8,(1+thetaDeviation n v))*Complex.exp (thetaLogTail v) := by
  have hm : Multipliable (fun n : ℕ => 1+thetaDeviation (n+8) v) :=
    Complex.multipliable_of_summable_log (Summable.of_norm_bounded thetaLogTail_majorant_sum.summable
      (thetaLogTail_term_majorant hv))
  rw [edge_factors_product,edge_factors_tail (v:=v) hv]
  exact (Multipliable.prod_mul_tprod_nat_mul' (f:=fun n : ℕ => 1+thetaDeviation n v) (k:=8) hm).symm

theorem theta_truncated_real (v : ℝ) :
    (∏ n ∈ range 8,(1+thetaDeviation n (v:ℂ))) = (thetaPolynomial.eval (v^2):ℝ) := by
  simp only [thetaPolynomial,Polynomial.eval_prod,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_X,Polynomial.eval_C,Complex.ofReal_prod]
  apply prod_congr rfl
  intro i _
  unfold thetaDeviation
  push_cast
  ring

theorem scaled_cosine_error {s : ℂ} (hs : ‖s-((inradius^2:ℝ):ℂ)‖ ≤ 0.23) :
    let z := ((π/spacing:ℝ):ℂ)^2*(s-((inradius^2:ℝ):ℂ))
    ‖cosineSum z-cosinePart z‖ ≤ 34/10^24 ∧
      ‖deriv (fun t => cosineSum t-cosinePart t) z‖ ≤ 23/10^23 := by
  let z := ((π/spacing:ℝ):ℂ)^2*(s-((inradius^2:ℝ):ℂ))
  have he : (π/spacing)^2 = π^2*sqrt 3/2 := by
    rw [spacing,div_pow,sq_sqrt (by positivity)]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  have hp : π^2 ≤ 3.142^2 := (sq_le_sq₀ pi_pos.le (by norm_num)).mpr (by
    have h := pi_interval.2; norm_num [piHi] at h; linarith)
  have hq : sqrt 3 ≤ 1.733 := by apply (sqrt_le_iff).mpr; norm_num
  have hk : (π/spacing)^2 ≤ 8.56 := by
    rw [he]
    nlinarith only [mul_le_mul hp hq (sqrt_nonneg _) (by norm_num)]
  have hz : ‖z‖ ≤ 1.97 := by
    dsimp [z]
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by unfold spacing; positivity : 0≤π/spacing)]
    exact (mul_le_mul hk hs (norm_nonneg _) (by norm_num)).trans (by norm_num)
  exact ⟨(cosineSum_tail z (by linarith)).trans (by
      have h := pow_le_pow_left₀ (norm_nonneg z) hz 13
      norm_num at h ⊢; linarith),
    (cosineSum_derivative_tail (z:=z) (by linarith)).trans (by
      have h := pow_le_pow_left₀ (norm_nonneg z) hz 12
      norm_num at h ⊢; linarith)⟩

end SphericalLogEnergy.Sector

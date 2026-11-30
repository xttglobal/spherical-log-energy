/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LatticeSector
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Triangular EisensteinSeries ArithmeticFunction
open scoped ArithmeticFunction.sigma

def divisorSeries (k : ℕ) (q : ℝ) : ℝ :=
  ∑' n : ℕ+, (σ (k-1) n:ℝ)*q^(n:ℕ)

def periodRatio : UpperHalfPlane := ⟨tau, by dsimp [tau]; positivity⟩

theorem unscaled_eisenstein (k : ℕ) :
    (∑' p : ℤ × ℤ, (((p.1:ℂ)+(p.2:ℂ)*tau)^k)⁻¹) =
      ∑' v, eisSummand k v periodRatio := by
  rw [← (finTwoArrowEquiv ℤ).symm.tsum_eq]
  rw [← (Equiv.prodComm ℤ ℤ).tsum_eq
    (fun p : ℤ × ℤ => eisSummand k ((finTwoArrowEquiv ℤ).symm p) periodRatio)]
  apply tsum_congr
  intro p
  simp [eisSummand,periodRatio,add_comm]

private theorem eisenstein_real_sum (k : ℕ) :
    (∑' n : ℕ+, (σ (k-1) n:ℂ)*Complex.exp (2*π*Complex.I*(periodRatio:ℂ))^(n:ℕ)) =
      (divisorSeries k nome:ℂ) := by
  have h : Complex.exp (2*π*Complex.I*(periodRatio:ℂ)) = (nome:ℂ) := by
    simpa [periodRatio,Function.Periodic.qParam] using qParam_tau
  rw [h,divisorSeries,Complex.ofReal_tsum]
  apply tsum_congr
  intro i
  push_cast
  rfl

/-- Fourier expansion of the actual absolutely convergent lattice sum used in the trial. -/
theorem latticeHarmonic_fourier (j : ℕ) (hj : 2 ≤ j) :
    let k := 2*j
    latticeHarmonic k = ((-1:ℝ)^j*(2*π/spacing)^k/((k:ℝ)*k.factorial))*
      (-(bernoulli k:ℝ)+2*k*divisorSeries k nome) := by
  dsimp only
  have hk : 3 ≤ 2*j := by omega
  have hj' : j ≠ 0 := by omega
  have hz := riemannZeta_two_mul_nat hj'
  have hI : (-2*(π:ℂ)*Complex.I)^(2*j) = ((-1:ℝ)^j*(2*π)^(2*j):ℝ) := by
    push_cast
    rw [pow_mul,show (-2*(π:ℂ)*Complex.I)^2 = (-1)*(2*(π:ℂ))^2 by
      rw [mul_pow,Complex.I_sq]; ring,mul_pow,← pow_mul]
  have he := tsum_eisSummand_eq_tsum_sigma_mul_cexp_pow hk (even_two_mul j) periodRatio
  rw [eisenstein_real_sum] at he
  push_cast at he
  rw [hz,hI] at he
  have hfac : (2*j).factorial = (2*j)*(2*j-1).factorial := by
    conv_lhs => rw [show 2*j = (2*j-1)+1 by omega,Nat.factorial_succ]
    rw [show 2*j-1+1 = 2*j by omega]
  have hf' : ((2*j).factorial:ℝ) = (2*(j:ℝ))*((2*j-1).factorial:ℝ) := by
    exact_mod_cast hfac
  have hp : (2:ℝ)^(2*j) = 2*2^(2*j-1) := by
    conv_lhs => rw [show 2*j = (2*j-1)+1 by omega,pow_succ]
    ring
  unfold latticeHarmonic
  simp_rw [mul_pow,mul_inv_rev,mul_comm _ (((spacing:ℂ)^(2*j))⁻¹)]
  rw [tsum_mul_left,unscaled_eisenstein,Nat.cast_mul,Nat.cast_two,he,← Complex.ofReal_pow,← Complex.ofReal_inv,
    Complex.re_ofReal_mul]
  push_cast
  simp only [← Complex.ofReal_ratCast,← Complex.ofReal_natCast,← Complex.ofReal_neg,
    ← Complex.ofReal_one,← Complex.ofReal_ofNat,← Complex.ofReal_pow,← Complex.ofReal_div,
    ← Complex.ofReal_mul,← Complex.ofReal_add,Complex.ofReal_re]
  have hsp : spacing ≠ 0 := by unfold spacing; positivity
  have hjr : (j:ℝ) ≠ 0 := by exact_mod_cast hj'
  rw [hf',div_pow,mul_pow, hp,pow_succ]
  field_simp
  <;> ring

end SphericalLogEnergy.Sector

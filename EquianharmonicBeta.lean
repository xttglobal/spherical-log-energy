/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic

noncomputable section
namespace SphericalLogEnergy.Triangular
open Real MeasureTheory

def periodDensity (u : ℝ) := u^(-(5/6):ℝ)*(1-u)^(-(1/2):ℝ)
def periodBeta : ℝ := ∫ u in (0:ℝ)..1, periodDensity u

theorem periodBeta_gamma : periodBeta = Gamma (1/6)*sqrt π/Gamma (2/3) := by
  have h : (periodBeta:ℂ) = Complex.betaIntegral ((1/6:ℝ):ℂ) ((1/2:ℝ):ℂ) := by
    unfold periodBeta Complex.betaIntegral
    rw [← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    change ((u^(-(5/6):ℝ)*(1-u)^(-(1/2):ℝ):ℝ):ℂ) = _
    rw [Complex.ofReal_mul,Complex.ofReal_cpow hu.1,
      Complex.ofReal_cpow (sub_nonneg.mpr hu.2)]
    push_cast
    norm_num
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by norm_num) (by norm_num),
    ← Complex.ofReal_add,show (1/6:ℝ)+1/2 = 2/3 by norm_num] at h
  simp only [Complex.Gamma_ofReal,Real.Gamma_one_half_eq,← Complex.ofReal_mul,
    ← Complex.ofReal_div,Complex.ofReal_inj] at h
  exact h

/-- Duplication and reflection give the real beta factor of the equianharmonic
half-period in terms of a single gamma value. -/
theorem periodBeta_normalized :
    2^(1/3:ℝ)*periodBeta/3 = Gamma (1/3)^3/(2*π) := by
  let A := Gamma (1/3)
  let B := Gamma (2/3)
  have hp : 0 < B := Gamma_pos_of_pos (by norm_num)
  have hD := Gamma_mul_Gamma_add_half (1/6:ℝ)
  rw [show (1/6:ℝ)+1/2 = 2/3 by norm_num,show 2*(1/6:ℝ) = 1/3 by norm_num,
    show (1:ℝ)-1/3 = 2/3 by norm_num] at hD
  change Gamma (1/6)*B = A*2^(2/3:ℝ)*sqrt π at hD
  have hR := Gamma_mul_Gamma_one_sub (1/3:ℝ)
  rw [show (1:ℝ)-1/3 = 2/3 by norm_num,show π*(1/3) = π/3 by ring,sin_pi_div_three] at hR
  change A*B = π/(sqrt 3/2) at hR
  have he : A*B*sqrt 3 = 2*π := by
    rw [hR]
    field_simp
    <;> ring
  have hs : (A*B)^2*3 = 4*π^2 := by
    have hh := congrArg (·^2) he
    rw [mul_pow,Real.sq_sqrt (by norm_num),mul_pow] at hh
    nlinarith only [hh]
  have h2 : (2:ℝ)^(1/3:ℝ)*2^(2/3:ℝ) = 2 := by
    rw [← rpow_add (by norm_num : (0:ℝ)<2),show (1/3:ℝ)+2/3 = 1 by norm_num,rpow_one]
  rw [periodBeta_gamma]
  change 2^(1/3:ℝ)*(Gamma (1/6)*sqrt π/B)/3 = A^3/(2*π)
  have hrep : Gamma (1/6) = A*2^(2/3:ℝ)*sqrt π/B := (eq_div_iff hp.ne').mpr hD
  rw [hrep]
  calc
    _ = (2^(1/3:ℝ)*2^(2/3:ℝ))*A*(sqrt π)^2/(3*B^2) := by ring
    _ = 2*A*π/(3*B^2) := by rw [h2,Real.sq_sqrt Real.pi_pos.le]
    _ = _ := by
      field_simp [hp.ne',Real.pi_ne_zero]
      linear_combination -A*hs

end SphericalLogEnergy.Triangular

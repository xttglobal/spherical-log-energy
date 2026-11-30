/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import UnitEdgeMoments
import EdgeHarmonicExpansion

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Finset MeasureTheory

/-- Real coefficients of (√3 + iu)^(2m) in the normalized edge parameter. -/
def edgeBinomial (m j : ℕ) : ℚ :=
  if j%2=0 then (Nat.fast_choose (2*m) j:ℚ)*3^(m-j/2)*(-1)^(j/2) else 0

def unitMode (m : ℕ) (u : ℝ) :=
  ∑ j ∈ range (2*m+1),(edgeBinomial m j:ℝ)*u^j

private theorem binomial_re (m j : ℕ) (hj : j ≤ 2*m) (u : ℝ) :
    (((u:ℂ)*Complex.I)^j*(sqrt 3:ℂ)^(2*m-j)*((2*m).choose j:ℕ)).re =
      (edgeBinomial m j:ℝ)*u^j := by
  rw [mul_pow]
  have he (k : ℕ) : Complex.I^(2*k) = (((-1:ℝ)^k:ℝ):ℂ) := by rw [pow_mul,Complex.I_sq]; push_cast; rfl
  by_cases h : j%2=0
  · let k := j/2
    have hk : j=2*k := by dsimp only [k]; omega
    have hs : (sqrt 3:ℂ)^(2*m-j) = (((3:ℝ)^(m-k):ℝ):ℂ) := by
      rw [show 2*m-j=2*(m-k) by omega,pow_mul,← Complex.ofReal_pow,sq_sqrt (by norm_num : (0:ℝ)≤3),Complex.ofReal_pow]
    rw [hs,hk,he]
    rw [← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_natCast,← Complex.ofReal_mul,Complex.ofReal_re]
    simp [edgeBinomial,← Nat.choose_eq_fast_choose]
    <;> ring
  · let k := j/2
    have hk : j=2*k+1 := by dsimp only [k]; omega
    have hI : Complex.I^j = (((-1:ℝ)^k:ℝ):ℂ)*Complex.I := by rw [hk,pow_succ,he]
    rw [hI,edgeBinomial,if_neg h]
    simp [Complex.mul_re,Complex.mul_im,← Complex.ofReal_pow]

theorem unitMode_eq (m : ℕ) (u : ℝ) :
    (⟨sqrt 3,u⟩^(2*m):ℂ).re = unitMode m u := by
  have he : (⟨sqrt 3,u⟩:ℂ) = (u:ℂ)*Complex.I+(sqrt 3:ℝ) := by apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  rw [he,add_pow,Complex.re_sum]
  exact sum_congr rfl fun j hj => binomial_re m j (by simpa [Nat.lt_succ_iff] using mem_range.mp hj) u

def unitSlopeCoeff (m j : ℕ) : ℚ := j*edgeBinomial m j
def unitSlope (m : ℕ) (u : ℝ) :=
  ∑ j ∈ range (2*m+1),(unitSlopeCoeff m j:ℝ)*u^(j-1)

theorem unitMode_hasDerivAt (m : ℕ) (u : ℝ) : HasDerivAt (unitMode m) (unitSlope m u) u := by
  apply HasDerivAt.fun_sum
  intro j _
  apply ((hasDerivAt_pow j u).const_mul (edgeBinomial m j:ℝ)).congr_deriv
  simp only [unitSlopeCoeff,Rat.cast_mul,Rat.cast_natCast]
  ring

def modeMean (m : ℕ) : ℚ := ∑ j ∈ range (2*m+1),edgeBinomial m j/(j+1:ℕ)

theorem unitMode_mean (m : ℕ) : (∫ u in (0:ℝ)..1,unitMode m u) = modeMean m := by
  unfold unitMode modeMean
  rw [intervalIntegral.integral_finsetSum (fun j _ =>
    (show Continuous (fun u : ℝ => (edgeBinomial m j:ℝ)*u^j) from continuous_const.mul (continuous_id.pow j)).intervalIntegrable ..)]
  push_cast
  apply sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_const_mul,unit_power_integral]
  push_cast
  ring

def modeCross (m n : ℕ) : ℚ := ∑ i ∈ range (2*m+1),∑ j ∈ range (2*n+1),
  unitSlopeCoeff m i*unitSlopeCoeff n j/((i-1)+(j-1)+1:ℕ)

theorem unitSlope_cross (m n : ℕ) :
    (∫ u in (0:ℝ)..1,unitSlope m u*unitSlope n u) = modeCross m n := by
  let c (i j : ℕ) := (unitSlopeCoeff m i:ℝ)*(unitSlopeCoeff n j:ℝ)
  let deg (i j : ℕ) := i-1+(j-1)
  have he (u : ℝ) : unitSlope m u*unitSlope n u =
      ∑ i ∈ range (2*m+1),∑ j ∈ range (2*n+1),c i j*u^(deg i j) := by
    simp only [unitSlope,sum_mul,mul_sum,c,deg,pow_add]
    rw [sum_comm]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    ring
  have hc (i j : ℕ) : Continuous (fun u : ℝ => c i j*u^(deg i j)) := continuous_const.mul (continuous_id.pow _)
  rw [intervalIntegral.integral_congr (fun u _ => he u),intervalIntegral.integral_finsetSum
    (fun i _ => (continuous_finsetSum _ (fun j _ => hc i j)).intervalIntegrable ..)]
  unfold modeCross
  push_cast
  apply sum_congr rfl; intro i _
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hc i j).intervalIntegrable ..)]
  apply sum_congr rfl; intro j _
  rw [intervalIntegral.integral_const_mul,unit_power_integral]
  simp only [c,deg,Nat.cast_add,Nat.cast_one]
  ring

def modeLinear (m : ℕ) : ℚ := ∑ j ∈ range (2*m+1),unitSlopeCoeff m j/(j+1:ℕ)

private theorem slope_mul_u (m : ℕ) (u : ℝ) : unitSlope m u*u =
    ∑ j ∈ range (2*m+1),(unitSlopeCoeff m j:ℝ)*u^j := by
  rw [unitSlope,sum_mul]
  apply sum_congr rfl; intro j _
  cases j with
  | zero => simp [unitSlopeCoeff]
  | succ n => rw [mul_assoc,← pow_succ]; rfl

theorem unitSlope_linear (m : ℕ) : (∫ u in (0:ℝ)..1,unitSlope m u*u) = modeLinear m := by
  simp_rw [slope_mul_u]
  rw [intervalIntegral.integral_finsetSum (fun j _ =>
    (show Continuous (fun u : ℝ => (unitSlopeCoeff m j:ℝ)*u^j) from continuous_const.mul (continuous_id.pow j)).intervalIntegrable ..)]
  unfold modeLinear
  push_cast
  apply sum_congr rfl; intro j _
  rw [intervalIntegral.integral_const_mul,unit_power_integral]
  push_cast
  ring

def modeRational (m : ℕ) : ℚ × ℚ :=
  (∑ j ∈ range (2*m+1),unitSlopeCoeff m j*(evenMomentCoefficients (j/2)).1,
   ∑ j ∈ range (2*m+1),unitSlopeCoeff m j*(evenMomentCoefficients (j/2)).2)

theorem unitSlope_rational (m : ℕ) :
    (∫ u in (0:ℝ)..1,unitSlope m u*u/(3+u^2)) =
      ((modeRational m).1:ℝ)+((modeRational m).2:ℝ)*(π/(6*sqrt 3)) := by
  let terms (j : ℕ) (u : ℝ) := (unitSlopeCoeff m j:ℝ)*(u^j/(3+u^2))
  have hc (j : ℕ) : Continuous (terms j) :=
    continuous_const.mul ((continuous_id.pow j).div (continuous_const.add (continuous_id.pow 2)) (fun u => by positivity))
  have he (u : ℝ) : unitSlope m u*u/(3+u^2)=∑ j ∈ range (2*m+1),terms j u := by
    rw [slope_mul_u,sum_div]; apply sum_congr rfl; intro j _; dsimp [terms]; ring
  rw [intervalIntegral.integral_congr (fun u _ => he u),intervalIntegral.integral_finsetSum (fun j _ => (hc j).intervalIntegrable ..)]
  simp only [modeRational,Rat.cast_sum,Rat.cast_mul,sum_mul,← sum_add_distrib]
  apply sum_congr rfl; intro j _
  dsimp only [terms]
  rw [intervalIntegral.integral_const_mul]
  have hm : (∫ u in (0:ℝ)..1,u^j/(3+u^2)) = edgeMoment j := by
    simp only [edgeMoment,edgeRationalMoment,sq_sqrt (by norm_num : (0:ℝ)≤3)]
  rw [hm]
  by_cases hj : j%2=0
  · have hh : edgeMoment j = ((evenMomentCoefficients (j/2)).1:ℝ)+
        ((evenMomentCoefficients (j/2)).2:ℝ)*(π/(6*sqrt 3)) :=
      by simpa only [show 2*(j/2)=j by omega] using evenMoment_value (j/2)
    rw [hh]
    ring
  · simp [unitSlopeCoeff,edgeBinomial,hj]

end SphericalLogEnergy.Sector

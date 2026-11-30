/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CalibrationArithmetic
import Mathlib.Algebra.BigOperators.Ring.Nat

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Finset

/-- Complex extension of the finite cosine factor in the archived integrand. -/
def finiteCosineC (s : ℂ) :=
  ∑ k ∈ range 13,(edgeCosineCoeff k:ℂ)*(s-(inradius^2:ℝ))^k

def translatedCosine (j : ℕ) : ℝ :=
  ∑ i ∈ range 13,edgeCosineCoeff i*((i.choose j:ℕ):ℝ)*(-inradius^2)^(i-j)

theorem complex_cosine_real (r : ℝ) : finiteCosineC (r:ℂ) = (latticeModel.cosine r:ℝ) := by
  rw [latticeModel_cosine]
  simp only [finiteCosineC,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_sub]

theorem finiteCosineC_translated (s : ℂ) : finiteCosineC s = ∑ j ∈ range 13,(translatedCosine j:ℂ)*s^j := by
  let a : ℂ := ((-inradius^2:ℝ):ℂ)
  have bin (i : ℕ) (hi : i<13) : (s+a)^i = ∑ j ∈ range 13,s^j*a^(i-j)*(i.choose j:ℕ) := by
    rw [add_pow]
    apply sum_subset (range_mono (by omega))
    intro j _ hj
    rw [Nat.choose_eq_zero_of_lt (by have := mt mem_range.mpr hj; omega),Nat.cast_zero,mul_zero]
  unfold finiteCosineC
  simp only [sub_eq_add_neg,← Complex.ofReal_neg]
  change (∑ k ∈ range 13,(edgeCosineCoeff k:ℂ)*(s+a)^k) = _
  calc
    _ = ∑ i ∈ range 13,∑ j ∈ range 13,(edgeCosineCoeff i:ℂ)*(s^j*a^(i-j)*(i.choose j:ℕ)) := by
      apply sum_congr rfl; intro i hi; rw [bin i (mem_range.mp hi),mul_sum]
    _ = _ := by
      rw [sum_comm]; apply sum_congr rfl; intro j _
      simp only [translatedCosine,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,
        Complex.ofReal_pow,sum_mul]
      apply sum_congr rfl; intro i _
      dsimp [a]; push_cast; ring

private def inputBall (b : Archive.Endpoints) := RationalBall.between b.lo b.hi

private def shiftedBall (j : ℕ) := RationalBall.sum (range 13) fun i =>
  (((inputBall Archive.ccBounds[i]!).mul (.point (i.choose j))).mul
    ((inputBall Archive.d2Bounds).neg.pow (i-j)))

private theorem shifted_mem (j : ℕ) : (shiftedBall j).mem (translatedCosine j) := by
  apply RationalBall.sum_mem
  intro i hi
  have hh := RationalBall.between_mem (edge_cosine_enclosed ⟨i,mem_range.mp hi⟩)
  have hd := RationalBall.between_mem geometric_constants_enclosed.2.1
  simpa only [inputBall,Rat.cast_natCast] using RationalBall.mul_mem (RationalBall.mul_mem hh
    (RationalBall.point_mem (i.choose j))) (RationalBall.pow_mem (RationalBall.neg_mem hd) (i-j))

private def ballMagnitude (b : RationalBall) : ℚ := |b.center|+b.error

private theorem abs_mem {b : RationalBall} {x : ℝ} (h : b.mem x) : |x| ≤ (ballMagnitude b:ℝ) := by
  have he := abs_sub_le x (b.center:ℝ) 0
  simp only [sub_zero] at he
  unfold ballMagnitude; push_cast
  change |x-(b.center:ℝ)| ≤ (b.error:ℝ) at h
  linarith only [he,h]

private theorem coefficient_check :
    ballMagnitude (shiftedBall 0) ≤ 1/10000 ∧
    2.7 ≤ (shiftedBall 1).center-(shiftedBall 1).error ∧
    (shiftedBall 1).center+(shiftedBall 1).error ≤ 2.8 ∧
    ∑ k ∈ range 11, ballMagnitude (shiftedBall (k+2))*(49/100:ℚ)^(k+1) ≤ 1.6 := by decide +kernel

private theorem translated_majorants :
    |translatedCosine 0| ≤ 1/10000 ∧ 2.7 ≤ translatedCosine 1 ∧ translatedCosine 1 ≤ 2.8 ∧
    ∑ k ∈ range 11, |translatedCosine (k+2)| *(0.49:ℝ)^(k+1) ≤ 1.6 := by
  obtain ⟨ha,hb,hc,hd⟩ := coefficient_check
  have h := abs_le.mp (shifted_mem 1)
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr hb
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hc
  push_cast at h₁ h₂
  have haCast := (Rat.cast_le (K:=ℝ)).mpr ha
  have hdCast := (Rat.cast_le (K:=ℝ)).mpr hd
  push_cast at haCast hdCast
  norm_num at haCast hdCast
  refine ⟨(abs_mem (shifted_mem 0)).trans haCast,by linarith [h.1],by linarith [h.2],?_⟩
  apply le_trans (sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (abs_mem (shifted_mem (k+2))) (by positivity))
  convert hdCast using 1 <;> norm_num

/-- The logarithm of the shifted finite polynomial splits into a logarithm of
s and one of a function with strictly positive real part on this annulus. -/
theorem cosine_quotient_bound {s : ℂ} (hl : 0.036 ≤ ‖s‖) (hu : ‖s‖ ≤ 0.49) :
    1 ≤ (finiteCosineC s/s).re ∧ ‖finiteCosineC s/s‖ ≤ 4.5 := by
  obtain ⟨h0,h1,h2,ht⟩ := translated_majorants
  have hs : 0 < ‖s‖ := by linarith
  have hn : s≠0 := norm_pos_iff.mp hs
  let g (j : ℕ) := (translatedCosine (j+2):ℂ)*s^(j+1)
  have he : finiteCosineC s/s-(translatedCosine 1:ℂ) =
      (translatedCosine 0:ℂ)/s + ∑ j ∈ range 11,g j := by
    rw [finiteCosineC_translated,sum_range_succ',sum_range_succ',add_div,add_div,sum_div]
    simp only [pow_zero,pow_one,mul_one,mul_div_cancel_right₀ _ hn]
    have hh (j : ℕ) : (translatedCosine (j+1+1):ℂ)*s^(j+1+1)/s=g j := by
      dsimp [g]; rw [pow_succ,←mul_assoc,mul_div_cancel_right₀ _ hn]
    simp_rw [hh]; norm_num [mul_div_cancel_right₀ _ hn]; ring
  have hb : ‖∑ j ∈ range 11,g j‖ ≤ 1.6 := by
    apply (norm_sum_le ..).trans
    apply le_trans _ ht
    apply sum_le_sum; intro i _
    simp only [g,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu _) (abs_nonneg _)
  have hz : ‖(translatedCosine 0:ℂ)/s‖ ≤ 0.01 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,div_le_iff₀ hs]; linarith
  have H : ‖finiteCosineC s/s-(translatedCosine 1:ℂ)‖ ≤ 1.61 := by
    rw [he]; exact (norm_add_le ..).trans (by linarith)
  have hr := (Complex.abs_re_le_norm _).trans H
  rw [Complex.sub_re,Complex.ofReal_re] at hr
  have hw := norm_sub_norm_le (finiteCosineC s/s) (translatedCosine 1:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤translatedCosine 1)] at hw
  exact ⟨by linarith [(abs_le.mp hr).1],by linarith⟩

end SphericalLogEnergy.Sector

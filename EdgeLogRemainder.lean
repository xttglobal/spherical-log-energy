/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EdgeProductTail
import FiniteTraceDisk

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Triangular Finset

def trueCosineC (s : ℂ) := cosineSum (((π/spacing:ℝ):ℂ)^2*(s-((inradius^2:ℝ):ℂ)))

theorem finiteCosineC_part (s : ℂ) :
    finiteCosineC s = cosinePart (((π/spacing:ℝ):ℂ)^2*(s-((inradius^2:ℝ):ℂ))) := by
  unfold finiteCosineC cosinePart
  apply sum_congr rfl
  intro k _
  simp only [edgeCosineCoeff,cosineTerm,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,
    mul_pow,←pow_mul]
  ring

def factorCorrection (n : ℕ) (a b : ℂ) := (thetaDeviation n a-thetaDeviation n b)/(1+thetaDeviation n b)

def productLogError (a b : ℂ) := Complex.log (1+(a-b)/b)+
  ∑ n ∈ range 8,Complex.log (1+factorCorrection n a b)+thetaLogTail a

def edgeLogError (s : ℂ) := productLogError (trueCosineC s) (finiteCosineC s)

private theorem nome_power {n : ℕ} : ‖(nome:ℂ)^(n+1)‖ ≤ 0.00434 := by
  have hb := edge_nome_small
  rw [norm_pow,pow_succ]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hb.trans (by norm_num)))).trans hb

private theorem factor_floor {b : ℂ} (hb : ‖b‖≤2.25) (n : ℕ) : 0.5≤‖1+thetaDeviation n b‖ := by
  have h := norm_sub_norm_le (1:ℂ) (1+thetaDeviation n b)
  simp only [norm_one,sub_add_eq_sub_sub,sub_self,zero_sub,norm_neg] at h
  linarith only [h,thetaDeviation_small hb n]

theorem factorCorrection_bound {a b : ℂ} (ha : ‖a‖≤2.25) (hb : ‖b‖≤2.25) (n : ℕ) :
    ‖factorCorrection n a b‖ ≤ 0.16*‖a-b‖ := by
  have hh : thetaDeviation n a-thetaDeviation n b=(4*(nome:ℂ)^(n+1)*(a+b))*(a-b) := by
    unfold thetaDeviation; ring
  have hn := factor_floor hb n
  have h₀ : ‖4*(nome:ℂ)^(n+1)*(a+b)‖ ≤ 0.08 := by
    rw [norm_mul,norm_mul,show ‖(4:ℂ)‖=(4:ℝ) by norm_num]
    have h := (norm_add_le a b).trans (add_le_add ha hb)
    nlinarith only [mul_le_mul (nome_power (n:=n)) h (norm_nonneg _) (by norm_num)]
  rw [factorCorrection,hh,norm_div,norm_mul,div_le_iff₀ (by linarith : 0<‖1+thetaDeviation n b‖)]
  have h := mul_le_mul_of_nonneg_right h₀ (norm_nonneg (a-b))
  nlinarith only [h,mul_le_mul_of_nonneg_left hn (norm_nonneg (a-b))]

theorem error_inputs {s : ℂ} (hl : 0.036 ≤ ‖s‖) (hu : ‖s‖ ≤ 0.49)
    (hx : ‖s-((inradius^2:ℝ):ℂ)‖ ≤ 0.23) :
    ‖trueCosineC s-finiteCosineC s‖ ≤ 34/10^24 ∧ 0.036 ≤ ‖finiteCosineC s‖ ∧
    ‖finiteCosineC s‖ ≤ 2.21 ∧ ‖trueCosineC s‖ ≤ 2.25 := by
  have he : ‖trueCosineC s-finiteCosineC s‖ ≤ 34/10^24 := by
    rw [finiteCosineC_part]
    exact (scaled_cosine_error hx).1
  obtain ⟨ha,hb,_⟩ := cosine_theta_band hl hu
  exact ⟨he,ha,hb,by linarith only [he,hb,norm_sub_norm_le (trueCosineC s) (finiteCosineC s)]⟩

theorem edgeLogError_bound {s : ℂ} (hl : 0.036 ≤ ‖s‖) (hu : ‖s‖ ≤ 0.49)
    (hx : ‖s-((inradius^2:ℝ):ℂ)‖ ≤ 0.23) : ‖edgeLogError s‖ ≤ 23/10^21 := by
  let a := trueCosineC s
  let b := finiteCosineC s
  obtain ⟨he,hlo,hhi,ha⟩ := error_inputs hl hu hx
  have hb : ‖b‖ ≤ 2.25 := hhi.trans (by norm_num)
  have hv : 0<‖b‖ := by linarith only [hlo]
  have hdiv : ‖(a-b)/b‖ ≤ 1/10^21 := by
    rw [norm_div,div_le_iff₀ hv]; linarith only [he,hlo]
  have hlog := Complex.norm_log_one_add_half_le_self (hdiv.trans (by norm_num))
  have hS : ‖∑ n ∈ range 8,Complex.log (1+factorCorrection n a b)‖ ≤ 8/10^23 := by
    apply (norm_sum_le ..).trans
    apply (sum_le_sum (g:=fun _ => (1:ℝ)/10^23) ?_).trans (by norm_num)
    intro n _
    have hf := factorCorrection_bound ha hb n
    have he' : ‖factorCorrection n a b‖ ≤ 6/10^24 := by linarith only [hf,he]
    exact (Complex.norm_log_one_add_half_le_self (he'.trans (by norm_num))).trans (by linarith only [he'])
  apply (norm_add_le ..).trans
  have ht := thetaLogTail_bound ha
  linarith only [norm_add_le (Complex.log (1+(a-b)/b)) (∑ n ∈ range 8,Complex.log (1+factorCorrection n a b)),hS,hdiv,hlog,ht]

theorem edgeProduct_error_exp {s : ℂ} (hl : 0.036 ≤ ‖s‖) (hu : ‖s‖ ≤ 0.49)
    (hx : ‖s-((inradius^2:ℝ):ℂ)‖ ≤ 0.23) :
    let a := trueCosineC s
    let b := finiteCosineC s
    b*(∏ n ∈ range 8,(1+thetaDeviation n b))*Complex.exp (edgeLogError s) = a*thetaSineProduct a := by
  let a := trueCosineC s
  let b := finiteCosineC s
  obtain ⟨_,hb₀,hb₁,ha⟩ := error_inputs hl hu hx
  have hb : ‖b‖≤2.25 := hb₁.trans (by norm_num)
  have hbn : b≠0 := norm_pos_iff.mp (by linarith only [hb₀])
  have han : a≠0 := by
    have h := (error_inputs hl hu hx).1
    exact norm_pos_iff.mp (by linarith only [h,hb₀,norm_sub_norm_le b a,norm_sub_rev a b])
  have he : 1+(a-b)/b=a/b := by field_simp [hbn]; ring
  have hq (n : ℕ) : 1+factorCorrection n a b=(1+thetaDeviation n a)/(1+thetaDeviation n b) := by
    unfold factorCorrection; field_simp [theta_factor_ne_zero hb n]; ring
  change b*(∏ n ∈ range 8,(1+thetaDeviation n b))*Complex.exp (productLogError a b)=a*thetaSineProduct a
  have hlog (n : ℕ) : Complex.exp (Complex.log (1+factorCorrection n a b)) =
      (1+thetaDeviation n a)/(1+thetaDeviation n b) := by
    rw [hq,Complex.exp_log (div_ne_zero (theta_factor_ne_zero ha n) (theta_factor_ne_zero hb n))]
  have ht := theta_product_eight (v:=a) ha
  rw [ht,productLogError,Complex.exp_add,Complex.exp_add,he,Complex.exp_log (div_ne_zero han hbn),Complex.exp_sum]
  simp_rw [hlog]
  rw [prod_div_distrib]
  field_simp [hbn,prod_ne_zero_iff.mpr (fun n _ => theta_factor_ne_zero hb n)] <;> ring

end SphericalLogEnergy.Sector

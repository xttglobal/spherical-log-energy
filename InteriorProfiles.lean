/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import OmittedModes
import ContourEnvelope
import SeriesActionError

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Finset Set

def finiteRadialProfile (s ell A : ℂ) (u x : ℝ) :=
  2*contourDelta s ell A u*(x:ℂ)+∑ k,(harmonicOrder k:ℂ)*modeDC s A u k*(x:ℂ)^(harmonicOrder k-1)

def finiteAngularProfile (s ell A T : ℂ) (u x : ℝ) :=
  contourAngularDelta s ell A u T*(x:ℂ)+∑ k,modeEC s A u k*(x:ℂ)^(harmonicOrder k-1)

def omittedRadialProfile (L A : ℂ) (u x : ℝ) := 2*deltaCorrection L A u*(x:ℂ)+tailRadial L A u x
def omittedAngularProfile (L A T : ℂ) (u x : ℝ) := angularCorrection L A T u*(x:ℂ)+tailAngular L A u x

/-- The bound for the tangential correction at real angular samples uses the
smaller parameter disk. The larger Bernstein ellipse is needed only by the finite quadrature. -/
private theorem interior_angular_bound {s ell A T : ℂ} {u : ℝ} (hl : 0.036≤‖s‖) (hu : ‖s‖≤0.4)
    (hlog : ‖ell‖≤26) (hA : ‖A‖≤2.2) (hT : ‖T‖≤2.3) :
    ‖contourAngularDelta s ell A u T‖ ≤ 1120 := by
  have hU : |(u:ℂ).im|≤69/260 := by norm_num
  have hs := hu.trans (by norm_num : (0.4:ℝ)≤0.49)
  have he := contour_delta_bound hl hs hlog hA hU
  obtain ⟨hD,hE⟩ := complex_mode_bounds hs hA hU
  have hd : ‖∑ k,(harmonicOrder k:ℂ)*modeDC s A u k‖ ≤ 12 := by
    apply (norm_sum_le ..).trans
    simpa only [norm_mul,Complex.norm_natCast] using hD
  have hf := (norm_sum_le ..).trans hE
  let a := 2*s*finiteTraceSlopeC s
  let b := (π:ℂ)*s
  let c := ∑ k,(harmonicOrder k:ℂ)*modeDC s A u k
  let e := 2*contourDelta s ell A u
  have ha : ‖a‖≤280 := by
    simp only [a,norm_mul]; norm_num
    nlinarith only [mul_le_mul hu (traceSlopeC_bound hl hs) (norm_nonneg _) (by norm_num)]
  have hb : ‖b‖≤2 := by
    simp only [b,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos]
    linarith only [mul_le_mul pi_lt_d2.le hu (norm_nonneg _) (by norm_num)]
  have hδ : ‖e‖≤188 := by simp only [e,norm_mul]; norm_num; linarith
  have H : ‖a+1-b-c-e‖≤483 := by
    have hh := norm_add_le a (1:ℂ); rw [norm_one] at hh
    linarith only [hh,norm_sub_le (a+1) b,norm_sub_le (a+1-b) c,norm_sub_le (a+1-b-c) e,ha,hb,hd,hδ]
  change ‖(a+1-b-c-e)*T-∑ k,modeEC s A u k‖ ≤ _
  apply (norm_sub_le ..).trans
  rw [norm_mul]
  linarith only [mul_le_mul H hT (norm_nonneg _) (by norm_num),hf]

theorem interior_profile_bounds {s ell A T L : ℂ} {u x : ℝ}
    (he : s=L^2) (hl : 0.27≤‖L‖) (hu : ‖L‖≤0.631) (hh : ‖L^2-((inradius^2:ℝ):ℂ)‖≤0.225)
    (hlog : ‖ell‖≤26) (hA : ‖A‖≤2.2) (hT : ‖T‖≤2.3) (hx : x∈Icc (0:ℝ) 1) :
    ‖finiteRadialProfile s ell A u x‖≤200*x ∧ ‖finiteAngularProfile s ell A T u x‖≤1125*x ∧
    ‖omittedRadialProfile L A u x‖≤(3/10^16)*x ∧ ‖omittedAngularProfile L A T u x‖≤(82/10^17)*x := by
  have hs₀ : 0.036≤‖s‖ := by rw [he,norm_pow]; nlinarith only [(sq_le_sq₀ (by norm_num) (norm_nonneg _)).mpr hl]
  have hs₁ : ‖s‖≤0.4 := by rw [he,norm_pow]; nlinarith only [(sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hu]
  have hs := hs₁.trans (by norm_num : (0.4:ℝ)≤0.49)
  have hU : |(u:ℂ).im|≤69/260 := by norm_num
  have hd := contour_delta_bound hs₀ hs hlog hA hU
  have hB := interior_angular_bound hs₀ hs₁ hlog hA hT (u:=u)
  obtain ⟨hD,hE⟩ := complex_mode_bounds hs hA hU
  have hp (k : Fin 12) : ‖(x:ℂ)^(harmonicOrder k-1)‖≤x :=
    profile_power hx (by unfold harmonicOrder; omega)
  have HH (f : Fin 12 → ℂ) : ‖∑ k,f k*(x:ℂ)^(harmonicOrder k-1)‖≤(∑ k,‖f k‖)*x := by
    apply (norm_sum_le ..).trans
    rw [sum_mul]
    exact sum_le_sum (fun k _ => (norm_mul ..).le.trans (mul_le_mul_of_nonneg_left (hp k) (norm_nonneg _)))
  have h := HH (fun k => (harmonicOrder k:ℂ)*modeDC s A u k)
  simp only [norm_mul,Complex.norm_natCast] at h
  have hDx := h.trans (mul_le_mul_of_nonneg_right hD hx.1)
  have hEx := (HH (modeEC s A u)).trans (mul_le_mul_of_nonneg_right hE hx.1)
  obtain ⟨_,hδ,hc⟩ := omitted_corrections (u:=u) hl hu hh hA hT
  obtain ⟨_,hR,hY⟩ := tail_profiles hu hA u hx
  have hnr : ‖(x:ℂ)‖=x := by simp [abs_of_nonneg hx.1]
  refine ⟨?_,?_,?_,?_⟩ <;> apply (norm_add_le ..).trans
  · rw [norm_mul,norm_mul,hnr]; norm_num
    nlinarith only [mul_le_mul_of_nonneg_right hd hx.1,hDx]
  · rw [norm_mul,hnr]; nlinarith only [mul_le_mul_of_nonneg_right hB hx.1,hEx,hx.1]
  · rw [norm_mul,norm_mul,hnr]; norm_num
    nlinarith only [mul_le_mul_of_nonneg_right hδ hx.1,hR,hx.1]
  · rw [norm_mul,hnr]
    nlinarith only [mul_le_mul_of_nonneg_right hc hx.1,hY,hx.1]

def raySeriesError (d m w : ℂ) (u : ℝ) :=
  let θ := m+w*(u:ℂ)
  let L := d/Complex.cos θ
  let s := L^2
  let ell := analyticLogRadius d θ
  let A := 6*w/(π:ℂ)
  let T := Complex.tan θ
  show ℂ from -traceCorrection s*(s-(π:ℂ)⁻¹)-
    energyRemainder (finiteRadialProfile s ell A u) (finiteAngularProfile s ell A T u)
      (omittedRadialProfile L A u) (omittedAngularProfile L A T u)/(2*(π:ℂ))

theorem raySeriesError_bound {d₀ m₀ w₀ u : ℝ} {d m w : ℂ}
    (H : ComplexParameters d₀ m₀ w₀ d m w) (h : u∈Icc (-1:ℝ) 1) :
    ‖raySeriesError d m w u‖ ≤ 81/10^15 := by
  let θ := m+w*(u:ℂ)
  let L := d/Complex.cos θ
  let s := L^2
  let T := Complex.tan θ
  let A := 6*w/(π:ℂ)
  let ell := analyticLogRadius d θ
  obtain ⟨hl,hu,hh,hT⟩ := interior_parameter_disk H h
  obtain ⟨z,hz,hU⟩ := unit_segment_image h
  obtain ⟨_,he,hA,_⟩ := ellipse_domain H (z:=z) (by rw [hz]) (by rw [hz]; norm_num)
  rw [hU] at he
  have hd := energyRemainder_numeric (fun x hx => interior_profile_bounds (L:=L) (s:=s) (T:=T) (ell:=ell) (A:=A)
    (u:=u) rfl hl hu hh he hA hT hx)
  have hδ := (omitted_corrections (u:=u) hl hu hh hA hT).1
  have hs : ‖s‖≤0.4 := by dsimp only [s]; rw [norm_pow]; nlinarith only [(sq_le_sq₀ (norm_nonneg L) (by norm_num)).mpr hu]
  have hnπ : ‖(π:ℂ)‖=π := by simp [abs_of_pos pi_pos]
  have hb : ‖s-(π:ℂ)⁻¹‖ ≤ 1.4 := by
    apply (norm_sub_le ..).trans
    rw [norm_inv,hnπ]
    linarith only [hs,inv_le_one_of_one_le₀ (show 1≤π by linarith [pi_gt_d2])]
  apply (norm_sub_le ..).trans
  rw [norm_mul,norm_neg,norm_div,norm_mul,hnπ]; norm_num
  have ediv : ‖energyRemainder (finiteRadialProfile s ell A u) (finiteAngularProfile s ell A T u)
      (omittedRadialProfile L A u) (omittedAngularProfile L A T u)‖/(2*π) ≤ 8/10^14 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [hd,pi_gt_d2])
  linarith only [ediv,mul_le_mul hδ hb (norm_nonneg _) (by norm_num)]

end SphericalLogEnergy.Sector

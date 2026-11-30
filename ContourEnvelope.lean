/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ContourIntegrand

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Finset Set

structure ContourDomain (d m w u : ℂ) : Prop where
  distance : 0<d.re
  cosine : 0<(Complex.cos (m+w*u)).re
  lower : 0.036 ≤ ‖(d/Complex.cos (m+w*u))^2‖
  upper : ‖(d/Complex.cos (m+w*u))^2‖ ≤ 0.49

theorem ellipse_domain {d₀ m₀ w₀ : ℝ} {d m w z : ℂ} (h : ComplexParameters d₀ m₀ w₀ d m w)
    (h₁ : 1≤‖z‖) (h₂ : ‖z‖≤13/10) :
    ContourDomain d m w (Gauss.joukowski z) ∧
    ‖analyticLogRadius d (m+w*Gauss.joukowski z)‖ ≤ 26 ∧
    ‖6*w/(π:ℂ)‖ ≤ 2.2 ∧ ‖Complex.tan (m+w*Gauss.joukowski z)‖ ≤ 4 := by
  let u := Gauss.joukowski z
  let θ := m+w*u
  obtain ⟨hr,hl,hu⟩ := ellipse_radius h h₁ h₂
  obtain ⟨_,hy⟩ := ellipse_angle h h₁ h₂
  have hd₀ : 0.282≤d₀ := by linarith [separation_radius_lower.trans h.admissible.distance]
  have he := abs_le.mp ((Complex.abs_re_le_norm (d-(d₀:ℂ))).trans h.distance)
  rw [Complex.sub_re,Complex.ofReal_re] at he
  have hd : 0.28 ≤ d.re := by linarith [he.1]
  have hc := (le_abs_self (Complex.cos θ).re).trans (Complex.abs_re_le_norm _)
  have hs : 0.4 ≤ ‖Complex.cos θ‖ := hr.trans hc
  have hdom : ContourDomain d m w u := by
    refine ⟨by linarith,by linarith,?_,?_⟩ <;> rw [norm_pow]
    · exact (by norm_num : (0.036:ℝ)≤0.19^2).trans ((sq_le_sq₀ (by norm_num) (norm_nonneg _)).mpr hl)
    · exact ((sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hu).trans (by norm_num)
  have hnorm := hd.trans ((le_abs_self _).trans (Complex.abs_re_le_norm d))
  have hd' : ‖d‖≤1 := by
    have H := norm_sub_norm_le d (d₀:ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<d₀)] at H
    have hr' := mul_le_of_le_one_right (by linarith [radius_enclosure.1] : 0≤clipRadius) (cos_le_one (m₀+w₀))
    linarith [h.distance,h.admissible.clipped,radius_enclosure.2]
  have hlog := complex_log_bound (by linarith : 0<‖d‖)
    ((inv_le_comm₀ (by linarith) (by norm_num : (0:ℝ)<3.6)).mpr (by linarith)) (hd'.trans (by norm_num))
  have hex : exp |θ.im| ≤ 1.5 := by
    rw [←inv_inv (exp |θ.im|),inv_le_comm₀ (by positivity) (by norm_num),←exp_neg]
    linarith only [one_sub_le_exp_neg |θ.im|,hy]
  have hcos := (complex_trig_bounds θ).1.trans hex
  have hlog' := complex_log_bound (by linarith : 0<‖Complex.cos θ‖)
    ((inv_le_comm₀ (by linarith) (by norm_num : (0:ℝ)<2.5)).mpr (by linarith)) (hcos.trans (by norm_num))
  refine ⟨hdom,?_,?_,?_⟩
  · unfold analyticLogRadius; rw [norm_mul]; norm_num
    linarith only [hlog,hlog',norm_sub_le (Complex.log d) (Complex.log (Complex.cos θ))]
  · have H := norm_sub_norm_le w (w₀:ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.admissible.width] at H
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos,div_le_iff₀ pi_pos]; norm_num
    linarith only [H,h.width,h.admissible.angle_bound,h.admissible.midpoint,pi_gt_d2]
  · change ‖Complex.sin θ/Complex.cos θ‖ ≤ 4
    rw [norm_div,div_le_iff₀ (by linarith : 0<‖Complex.cos θ‖)]
    linarith only [(complex_trig_bounds θ).2,hex,hs]

theorem unit_segment_image {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    ∃ z : ℂ, ‖z‖=1 ∧ Gauss.joukowski z=(x:ℂ) := by
  let θ := Real.arccos x
  refine ⟨Complex.exp ((θ:ℂ)*Complex.I),Complex.norm_exp_ofReal_mul_I _,?_⟩
  rw [Gauss.joukowski,← Complex.exp_neg,show -((θ:ℂ)*Complex.I) = -(θ:ℂ)*Complex.I by ring,
    ← Complex.two_cos,← Complex.ofReal_cos,show cos θ=x from cos_arccos hx.1 hx.2]
  ring

theorem contour_core_bound {d m w u : ℂ} (h : ContourDomain d m w u)
    (hlog : ‖analyticLogRadius d (m+w*u)‖≤26) (hA : ‖6*w/(π:ℂ)‖≤2.2)
    (hU : |u.im|≤69/260) (hT : ‖Complex.tan (m+w*u)‖≤4) :
    ‖contourIntegrand d m w u‖ ≤ 500000 := by
  let θ := m+w*u
  let s := (d/Complex.cos θ)^2
  let ell := analyticLogRadius d θ
  let A := 6*w/(π:ℂ)
  let D : Fin 13 → ℂ := Fin.cases (contourDelta s ell A u) (modeDC s A u)
  let E : Fin 13 → ℂ := Fin.cases (contourAngularDelta s ell A u (Complex.tan θ)) (modeEC s A u)
  have hd := contour_delta_bound h.lower h.upper hlog hA hU
  have he := contour_angular_bound h.lower h.upper hlog hA hU hT
  obtain ⟨hM,hN⟩ := complex_mode_bounds h.upper hA hU
  have hD : (∑ i,(modeOrder i:ℝ)*‖D i‖) ≤ 200 := by
    rw [Fin.sum_univ_succ]
    simp only [modeOrder,D,Fin.cases_zero,Fin.cases_succ,Nat.cast_ofNat]
    linarith
  have hE : (∑ i,‖E i‖) ≤ 2204 := by
    rw [Fin.sum_univ_succ]; simp only [E,Fin.cases_zero,Fin.cases_succ]; linarith
  have hdir : ‖complexDirichlet D E‖ ≤ 1300000 := by
    apply (dirichlet_complex_bound D E).trans
    have H := (sq_le_sq₀ (by positivity) (by norm_num)).mpr hD
    have K := (sq_le_sq₀ (by positivity) (by norm_num)).mpr hE
    linarith
  have hnormπ : ‖(π:ℂ)‖=π := by simp [abs_of_pos pi_pos]
  have hdir' : ‖complexDirichlet D E/(2*(π:ℂ))‖ ≤ 220000 := by
    rw [norm_div,norm_mul,hnormπ]; norm_num
    rw [div_le_iff₀ (by positivity)]; linarith only [hdir,pi_gt_d2]
  let q := (π:ℂ)*s^2/8-s/2+ell/(4*(π:ℂ))
  have hs : ‖s‖≤0.49 := h.upper
  have hq : ‖q‖ ≤ 10 := by
    unfold q
    apply (norm_add_le ..).trans
    have hS := norm_sub_le ((π:ℂ)*s^2/8) (s/2)
    simp only [norm_div,norm_mul,norm_pow,hnormπ] at hS ⊢
    norm_num at hS ⊢
    have h1 := (sq_le_sq₀ (norm_nonneg s) (by norm_num)).mpr hs
    have h2 := mul_le_mul pi_lt_d2.le h1 (sq_nonneg _) (by norm_num)
    have h3 : ‖ell‖/(4*π) ≤ 3 := (div_le_iff₀ (by positivity)).mpr (by linarith only [hlog,pi_gt_d2])
    linarith
  let F := finiteTraceC s ell*(s-(π:ℂ)⁻¹)
  have hF : ‖F‖ ≤ 130 := by
    have hHi : ‖s-(π:ℂ)⁻¹‖ ≤ 2 := by
      apply (norm_sub_le ..).trans
      rw [norm_inv,hnormπ]
      have H : π⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [pi_gt_d2])
      linarith
    exact (norm_mul ..).le.trans ((mul_le_mul (traceC_bound h.lower h.upper hlog) hHi (norm_nonneg _) (by norm_num)).trans (by norm_num))
  let P := (edgePressure:ℂ)*s/2
  have hP : ‖P‖ ≤ 1 := by
    simp only [P,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs]; norm_num
    nlinarith only [mul_le_mul contour_coefficients.1 hs (norm_nonneg _) (by norm_num)]
  let G := complexDirichlet D E/(2*(π:ℂ))
  change ‖q-F-G-P-(angleCoefficient:ℂ)‖ ≤ _
  have hβ : ‖(angleCoefficient:ℂ)‖≤0.202 := by simpa using contour_coefficients.2
  linarith only [norm_sub_le q F,norm_sub_le (q-F) G,norm_sub_le (q-F-G) P,norm_sub_le (q-F-G-P) (angleCoefficient:ℂ),
    hq,hF,hdir',hP,hβ]

end SphericalLogEnergy.Sector

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EllipseGeometry
import SectorCosine

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Set Metric Triangular

private theorem cosine_near_real {a : ℝ} {z : ℂ} (hz : ‖z-(a:ℂ)‖ ≤ 0.004) :
    ‖Complex.cos z-(cos a:ℝ)‖ ≤ 0.0041 := by
  let B := closedBall (a:ℂ) 0.004
  have h (v : ℂ) (hv : v∈B) : ‖deriv Complex.cos v‖ ≤ 1.01 := by
    have him := (Complex.abs_im_le_norm (v-(a:ℂ))).trans (show ‖v-(a:ℂ)‖≤0.004 by
      simpa only [B,mem_closedBall,dist_eq_norm] using hv)
    rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at him
    rw [Complex.deriv_cos,norm_neg]
    apply (complex_trig_bounds v).2.trans
    rw [← inv_inv (exp |v.im|),inv_le_comm₀ (by positivity) (by norm_num),←exp_neg]
    linarith only [one_sub_le_exp_neg |v.im|,him]
  have H := (convex_closedBall (a:ℂ) (0.004:ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun v _ => Complex.differentiableAt_cos) h (mem_closedBall_self (by norm_num))
    (show z∈B by simpa [B,mem_closedBall,dist_eq_norm] using hz)
  rw [← Complex.ofReal_cos] at H
  linarith

/-- At a real angular node the complex parameter polydisc stays close to the
physical radius. The final estimate leaves a disk of radius 0.004 for Cauchy's
estimate on the error in the logarithmic edge slope. -/
theorem interior_parameter_disk_strong {d₀ m₀ w₀ x : ℝ} {d m w : ℂ}
    (H : ComplexParameters d₀ m₀ w₀ d m w) (hx : x∈Icc (-1:ℝ) 1) :
    let θ := m+w*(x:ℂ)
    let L := d/Complex.cos θ
    0.27 ≤ ‖L‖ ∧ ‖L‖ ≤ 0.6309 ∧ ‖L^2-((inradius^2:ℝ):ℂ)‖ ≤ 0.225 ∧ ‖Complex.tan θ‖ ≤ 2.3 := by
  let a := m₀+w₀*x
  let θ := m+w*(x:ℂ)
  let L₀ := d₀/cos a
  let L := d/Complex.cos θ
  have ht : ‖θ-(a:ℂ)‖ ≤ 0.004 := by
    have he : θ-(a:ℂ)=(m-(m₀:ℂ))+(w-(w₀:ℂ))*(x:ℂ) := by dsimp [θ,a]; push_cast; ring
    rw [he]
    apply (norm_add_le ..).trans
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    linarith only [H.midpoint,mul_le_mul H.width (abs_le.mpr hx) (abs_nonneg _) (by norm_num)]
  have hc := cosine_near_real ht
  obtain ⟨hpos,hdL,hLR⟩ := H.admissible.radial_length_bounds hx
  have hd : 0.282≤d₀ := by linarith [separation_radius_lower.trans H.admissible.distance]
  have Llo : 0.282≤L₀ := hd.trans hdL
  have Lhi : L₀≤0.6205 := hLR.trans (radius_enclosure.2.trans (by norm_num))
  have hc₀ : L₀*cos a=d₀ := div_mul_cancel₀ _ hpos.ne'
  have hc0 : 0.45 ≤ cos a := by
    nlinarith only [hc₀,hd,mul_le_mul_of_nonneg_right Lhi hpos.le]
  have hc1 : 0.445 ≤ ‖Complex.cos θ‖ := by
    have h := norm_sub_norm_le ((cos a:ℝ):ℂ) (Complex.cos θ)
    rw [norm_sub_rev,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos] at h
    linarith
  have hn : Complex.cos θ≠0 := norm_pos_iff.mp (by linarith)
  have hdiff : ‖L-(L₀:ℂ)‖ ≤ 0.0103 := by
    have he : L-(L₀:ℂ)=((d-(d₀:ℂ))+(L₀:ℂ)*((cos a:ℝ)-Complex.cos θ))/Complex.cos θ := by
      have h := congrArg Complex.ofReal hc₀
      rw [Complex.ofReal_mul] at h
      dsimp only [L]
      field_simp [hn]
      linear_combination -h
    rw [he,norm_div,div_le_iff₀ (by linarith : 0<‖Complex.cos θ‖)]
    apply (norm_add_le ..).trans
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<L₀),norm_sub_rev ((cos a:ℝ):ℂ) (Complex.cos θ)]
    linarith only [H.distance,mul_le_mul Lhi hc (norm_nonneg _) (by norm_num),hc1]
  have hlo := norm_sub_norm_le (L₀:ℂ) L
  rw [norm_sub_rev] at hlo
  have hhi := norm_sub_norm_le L (L₀:ℂ)
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<L₀)] at hlo hhi
  have hL : ‖L‖ ≤ 0.6309 := by linarith
  have hS : ‖L^2-(L₀:ℂ)^2‖ ≤ 0.013 := by
    rw [sq_sub_sq,norm_mul]
    have hh := norm_add_le L (L₀:ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<L₀)] at hh
    have hsum : ‖L+(L₀:ℂ)‖ ≤ 1.252 := by linarith
    first
    | exact (mul_le_mul hdiff hsum (norm_nonneg _) (by norm_num)).trans (by norm_num)
    | exact (mul_le_mul hsum hdiff (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hb := geometric_constants_enclosed.2.1
  norm_num [Archive.Endpoints.contains,Archive.d2Bounds] at hb
  have h₀ : |L₀^2-inradius^2| ≤ 0.211 := by
    have hh := (sq_le_sq₀ (by linarith) (by norm_num)).mpr Lhi
    have hl := (sq_le_sq₀ (by norm_num) (by linarith)).mpr Llo
    apply abs_le.mpr; constructor <;> linarith [hb.1,hb.2]
  refine ⟨by linarith,hL,?_,?_⟩
  · have h := norm_add_le (L^2-(L₀:ℂ)^2) ((L₀:ℂ)^2-((inradius^2:ℝ):ℂ))
    rw [sub_add_sub_cancel,← Complex.ofReal_pow,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h
    change ‖L^2-((inradius^2:ℝ):ℂ)‖≤0.225
    simpa only [Complex.ofReal_pow] using h.trans (show ‖L^2-((L₀^2:ℝ):ℂ)‖+|L₀^2-inradius^2|≤0.225 by
      rw [Complex.ofReal_pow]; linarith only [hS,h₀])
  · have hi := (Complex.abs_im_le_norm (θ-(a:ℂ))).trans ht
    rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at hi
    have he : exp |θ.im| ≤ 1.01 := by
      rw [← inv_inv (exp |θ.im|),inv_le_comm₀ (by positivity) (by norm_num),←exp_neg]
      linarith only [one_sub_le_exp_neg |θ.im|,hi]
    change ‖Complex.sin θ/Complex.cos θ‖ ≤ _
    rw [norm_div,div_le_iff₀ (by linarith : 0<‖Complex.cos θ‖)]
    linarith only [(complex_trig_bounds θ).2,he,hc1]

theorem interior_parameter_disk {d₀ m₀ w₀ x : ℝ} {d m w : ℂ}
    (H : ComplexParameters d₀ m₀ w₀ d m w) (hx : x∈Icc (-1:ℝ) 1) :
    let θ := m+w*(x:ℂ)
    let L := d/Complex.cos θ
    0.27 ≤ ‖L‖ ∧ ‖L‖ ≤ 0.631 ∧ ‖L^2-((inradius^2:ℝ):ℂ)‖ ≤ 0.225 ∧ ‖Complex.tan θ‖ ≤ 2.3 := by
  obtain ⟨hl,hu,hh,hT⟩ := interior_parameter_disk_strong H hx
  exact ⟨hl,hu.trans (by norm_num),hh,hT⟩

end SphericalLogEnergy.Sector

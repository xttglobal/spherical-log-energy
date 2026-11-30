/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BernsteinQuadrature
import SectorBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Set

/-- Semiaxes of the Bernstein ellipse at parameter 13/10, also enclosing
the whole image of the annulus used for the contour deformation. -/
theorem joukowski_box {z : ℂ} (hlo : 1 ≤ ‖z‖) (hhi : ‖z‖ ≤ 13/10) :
    |(Gauss.joukowski z).re| ≤ 269/260 ∧ |(Gauss.joukowski z).im| ≤ 69/260 ∧
    ‖Gauss.joukowski z‖ ≤ 13/10 := by
  let t := ‖z‖
  have ht : 0<t := by linarith
  have ht₂ : 0<t^2 := sq_pos_of_pos ht
  have H : |z.re| ≤ t := Complex.abs_re_le_norm _
  have K : |z.im| ≤ t := Complex.abs_im_le_norm _
  have htre : (Gauss.joukowski z).re = z.re*((1+t⁻¹^2)/2) := by
    rw [Gauss.joukowski,Complex.div_ofNat_re,Complex.add_re,Complex.inv_re,Complex.normSq_eq_norm_sq]
    dsimp [t]; ring
  have htim : (Gauss.joukowski z).im = z.im*((1-t⁻¹^2)/2) := by
    rw [Gauss.joukowski,Complex.div_ofNat_im,Complex.add_im,Complex.inv_im,Complex.normSq_eq_norm_sq]
    dsimp [t]; ring
  have hi : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlo
  have hi₂ : t⁻¹^2 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr ht.le) hi
  have hp : (t-13/10)*(t-10/13) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hx : t*((1+t⁻¹^2)/2) ≤ 269/260 := by
    rw [show t*((1+t⁻¹^2)/2)=(t^2+1)/(2*t) by field_simp [ht.ne']]
    apply (div_le_iff₀ (by positivity)).mpr; nlinarith
  have hy : t*((1-t⁻¹^2)/2) ≤ 69/260 := by
    rw [show t*((1-t⁻¹^2)/2)=(t^2-1)/(2*t) by field_simp [ht.ne']]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hhi) (by linarith : 0≤t+10/13)]
  refine ⟨?_,?_,?_⟩
  · rw [htre,abs_mul,abs_of_nonneg (by positivity : 0≤(1+t⁻¹^2)/2)]
    exact (mul_le_mul_of_nonneg_right H (by positivity)).trans hx
  · rw [htim,abs_mul,abs_of_nonneg (by linarith : 0≤(1-t⁻¹^2)/2)]
    exact (mul_le_mul_of_nonneg_right K (by linarith)).trans hy
  · rw [Gauss.joukowski,norm_div]
    norm_num
    have h := norm_add_le z z⁻¹
    rw [norm_inv] at h
    linarith

theorem complex_cos_re (z : ℂ) : (Complex.cos z).re = cos z.re*cosh z.im := by
  rw [Complex.cos_eq,← Complex.ofReal_cos,← Complex.ofReal_cosh,← Complex.ofReal_sin,← Complex.ofReal_sinh,
    ← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.sub_re,Complex.mul_I_re,Complex.ofReal_im,Complex.ofReal_re]
  ring

theorem complex_trig_bounds (z : ℂ) :
    ‖Complex.cos z‖ ≤ exp |z.im| ∧ ‖Complex.sin z‖ ≤ exp |z.im| := by
  have h₁ : ‖Complex.exp (z*Complex.I)‖ ≤ exp |z.im| := by
    rw [Complex.norm_exp,Complex.mul_I_re]; exact exp_le_exp.mpr (neg_le_abs _)
  have h₂ : ‖Complex.exp (-z*Complex.I)‖ ≤ exp |z.im| := by
    rw [Complex.norm_exp,Complex.mul_I_re,Complex.neg_im,neg_neg]; exact exp_le_exp.mpr (le_abs_self _)
  constructor
  · rw [Complex.cos,norm_div]; norm_num
    rw [neg_mul] at h₂
    linarith only [norm_add_le (Complex.exp (z*Complex.I)) (Complex.exp (-(z*Complex.I))),h₁,h₂]
  · rw [Complex.sin,norm_div,norm_mul,Complex.norm_I,mul_one]; norm_num
    rw [neg_mul] at h₂
    linarith only [norm_sub_le (Complex.exp (-(z*Complex.I))) (Complex.exp (z*Complex.I)),h₁,h₂]

structure ComplexParameters (d₀ m₀ w₀ : ℝ) (d m w : ℂ) : Prop where
  admissible : Admissible d₀ m₀ w₀
  distance : ‖d-(d₀:ℂ)‖ ≤ 0.002
  midpoint : ‖m-(m₀:ℂ)‖ ≤ 0.002
  width : ‖w-(w₀:ℂ)‖ ≤ 0.002

theorem ellipse_angle {d₀ m₀ w₀ : ℝ} {d m w z : ℂ} (h : ComplexParameters d₀ m₀ w₀ d m w)
    (hlo : 1≤‖z‖) (hhi : ‖z‖≤13/10) :
    let θ := m+w*Gauss.joukowski z
    |θ.re| ≤ m₀+w₀+0.044 ∧ |θ.im| ≤ 0.3 := by
  let u := Gauss.joukowski z
  let θ₀ : ℂ := m₀+(w₀:ℂ)*u
  let e : ℂ := (m-(m₀:ℂ))+(w-(w₀:ℂ))*u
  have he : m+w*u=θ₀+e := by dsimp [θ₀,e]; ring
  have ⟨hr,hi,hn⟩ := joukowski_box hlo hhi
  have hnorm : ‖e‖ ≤ 0.0046 := by
    apply (norm_add_le ..).trans; rw [norm_mul]
    linarith only [h.midpoint,mul_le_mul h.width hn (norm_nonneg u) (by norm_num)]
  have hre := (Complex.abs_re_le_norm e).trans hnorm
  have him := (Complex.abs_im_le_norm e).trans hnorm
  have hw := h.admissible.width
  have hm := h.admissible.midpoint
  have hw' := h.admissible.angle_bound
  have X : |θ₀.re| ≤ m₀+w₀+0.039 := by
    simp only [θ₀,Complex.add_re,Complex.ofReal_re,Complex.re_ofReal_mul]
    apply (abs_add_le ..).trans
    rw [abs_of_nonneg hm,abs_mul,abs_of_nonneg hw]
    nlinarith only [mul_le_mul_of_nonneg_left hr hw,hw',hm]
  have Y : |θ₀.im| ≤ 0.295 := by
    simp only [θ₀,Complex.add_im,Complex.ofReal_im,zero_add,Complex.im_ofReal_mul,abs_mul,abs_of_nonneg hw]
    nlinarith only [mul_le_mul_of_nonneg_left hi hw,hw',hm]
  change |(m+w*u).re| ≤ _ ∧ |(m+w*u).im| ≤ _
  rw [he,Complex.add_re,Complex.add_im]
  exact ⟨(abs_add_le ..).trans (by linarith),(abs_add_le ..).trans (by linarith)⟩

theorem ellipse_radius {d₀ m₀ w₀ : ℝ} {d m w z : ℂ} (h : ComplexParameters d₀ m₀ w₀ d m w)
    (hlo : 1≤‖z‖) (hhi : ‖z‖≤13/10) :
    let θ := m+w*Gauss.joukowski z
    0.4 ≤ (Complex.cos θ).re ∧ 0.19 ≤ ‖d/Complex.cos θ‖ ∧ ‖d/Complex.cos θ‖ ≤ 0.7 := by
  let θ := m+w*Gauss.joukowski z
  obtain ⟨hx,hy⟩ := ellipse_angle h hlo hhi
  have H := h.admissible
  have hd : 0.282≤d₀ := by linarith [separation_radius_lower.trans H.distance]
  have hcl := H.clipped
  have cpos : 0 < cos (m₀+w₀) := cos_pos_of_mem_Ioo ⟨by linarith [H.midpoint,H.width,pi_pos],H.angle⟩
  have hc0 : 0.45 ≤ cos (m₀+w₀) := by
    nlinarith only [hd,hcl,mul_le_mul_of_nonneg_right radius_enclosure.2 cpos.le]
  have hπ : m₀+w₀+0.044 ≤ π := by linarith [H.angle_bound,pi_gt_d2]
  have hc := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ.re) hπ hx
  rw [cos_abs] at hc
  have he := abs_le.mp (abs_cos_sub_cos_le (m₀+w₀+0.044) (m₀+w₀))
  rw [show m₀+w₀+0.044-(m₀+w₀) = 0.044 by ring,abs_of_pos (by norm_num : (0:ℝ)<0.044)] at he
  have hc' : cos (m₀+w₀)-0.044 ≤ (Complex.cos θ).re := by
    rw [complex_cos_re]
    have hp : 0 ≤ cos θ.re := by linarith [he.1]
    linarith only [mul_le_mul_of_nonneg_left (one_le_cosh θ.im) hp,he.1,hc]
  have hn := (le_abs_self (Complex.cos θ).re).trans (Complex.abs_re_le_norm _)
  have hcpos : 0 < ‖Complex.cos θ‖ := by linarith
  have hd₁ := norm_sub_norm_le d (d₀:ℂ)
  have hd₂ := norm_sub_norm_le (d₀:ℂ) d
  rw [norm_sub_rev] at hd₂
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤d₀)] at hd₁ hd₂
  change 0.4 ≤ (Complex.cos θ).re ∧ 0.19 ≤ ‖d/Complex.cos θ‖ ∧ ‖d/Complex.cos θ‖ ≤ 0.7
  rw [norm_div]
  refine ⟨by linarith,(le_div_iff₀ hcpos).mpr ?_,(div_le_iff₀ hcpos).mpr ?_⟩
  · have hcos := (complex_trig_bounds θ).1
    have happ : exp |θ.im| ≤ 10/7 := by
      rw [← inv_inv (exp |θ.im|),inv_le_comm₀ (by positivity) (by norm_num),← exp_neg]
      linarith only [one_sub_le_exp_neg |θ.im|,hy]
    linarith only [hcos,happ,hd,hd₂,h.distance]
  · nlinarith only [hd₁,h.distance,hcl,mul_le_mul_of_nonneg_right radius_enclosure.2 cpos.le,hc0,hc',hn]

end SphericalLogEnergy.Sector

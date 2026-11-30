/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ContourHolomorphic
import ContourReal

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Set Metric Finset MeasureTheory

/-- Uniform complex quadrature bound, including all three parameter perturbations
used to transfer second derivatives on the hexagon reference box. -/
theorem complex_physical_quadrature {d₀ m₀ w₀ : ℝ} {d m w : ℂ}
    (H : ComplexParameters d₀ m₀ w₀ d m w) :
    ‖w*(∫ x in (-1:ℝ)..1, contourIntegrand d m w x)-
      w*∑ i,(Gauss.weight i:ℂ)*contourIntegrand d m w (Gauss.node i)‖ ≤ 28/10^16 := by
  let F (u : ℂ) := w*contourIntegrand d m w u
  have hdom {x : ℝ} (hx : x∈Icc (-1:ℝ) 1) : ContourDomain d m w (x:ℂ) := by
    obtain ⟨z,hn,hz⟩ := unit_segment_image hx
    rw [←hz]
    exact (ellipse_domain H (by rw [hn]) (by rw [hn]; norm_num)).1
  have hF {u : ℂ} (h : ContourDomain d m w u) : DifferentiableAt ℂ F u :=
    (contour_differentiableAt (d:=fun _ => d) (m:=fun _ => m) (w:=fun _ => w) (u:=id)
      (differentiableAt_const d) (differentiableAt_const m) (differentiableAt_const w) differentiableAt_id h).const_mul _
  have hcont : ContinuousOn (fun x : ℝ => F x) (uIcc (-1:ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num)]
    intro x hx
    exact ((hF (hdom hx)).continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hd {z : ℂ} (hz : z ∈ closedBall (0:ℂ) (13/10) \ ball 0 1) : DifferentiableAt ℂ (F ∘ Gauss.joukowski) z := by
    have hlo : 1≤‖z‖ := by simpa [mem_ball] using hz.2
    have hhi : ‖z‖≤13/10 := by simpa [mem_closedBall] using hz.1
    have hn : z≠0 := norm_pos_iff.mp (by linarith)
    apply (hF (ellipse_domain H hlo hhi).1).comp z
    unfold Gauss.joukowski
    fun_prop
  have hw : ‖w‖ ≤ 1.2 := by
    have hn := norm_sub_norm_le w (w₀:ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg H.admissible.width] at hn
    linarith only [hn,H.width,H.admissible.angle_bound,H.admissible.midpoint]
  have hb (z : ℂ) (hz : ‖z‖=13/10) : ‖F (Gauss.joukowski z)‖ ≤ 600000 := by
    have hl : 1≤‖z‖ := by rw [hz]; norm_num
    obtain ⟨hm,he,hA,hT⟩ := ellipse_domain H hl hz.le
    have hU := (joukowski_box hl hz.le).2.1
    change ‖w*contourIntegrand d m w (Gauss.joukowski z)‖ ≤ _
    rw [norm_mul]
    exact (mul_le_mul hw (contour_core_bound hm he hA hU hT) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have h := Gauss.quadrature_bernstein_error F (by norm_num : (1:ℝ)<13/10)
    (by norm_num : (0:ℝ)≤600000) (hcont.intervalIntegrable) (fun _ hz => hd hz) hb
  change ‖(∫ x in (-1:ℝ)..1, w*contourIntegrand d m w x)-
    ∑ i,(Gauss.weight i:ℂ)*(w*contourIntegrand d m w (Gauss.node i))‖ ≤ _ at h
  rw [intervalIntegral.integral_const_mul] at h
  simp_rw [mul_left_comm (Gauss.weight _:ℂ) w] at h
  rw [← mul_sum] at h
  exact h.trans (by norm_num)

theorem physical_quadrature_error {d m w : ℝ} (H : Admissible d m w) :
    |(w*(∫ x in (-1:ℝ)..1, latticeModel.integrand d m w x)-latticeModel.gamma)-
      latticeModel.finiteAction d m w| ≤ 28/10^16 := by
  have hd : 0.282≤d := by linarith [separation_radius_lower.trans H.distance]
  have hF {x : ℝ} (hx : x∈Icc (-1:ℝ) 1) :
      contourIntegrand (d:ℂ) (m:ℂ) (w:ℂ) (x:ℂ) = (latticeModel.integrand d m w x:ℝ) := by
    obtain ⟨h₀,h₁,h₂⟩ := H.radial_length_bounds hx
    apply contourIntegrand_real (by linarith) h₀
    · nlinarith only [((sq_le_sq₀ (by norm_num) (by linarith)).mpr (hd.trans h₁))]
    · nlinarith only [((sq_le_sq₀ (by linarith) (by norm_num)).mpr (h₂.trans radius_enclosure.2))]
  have hi : (∫ x in (-1:ℝ)..1, contourIntegrand (d:ℂ) m w x)=
      ((∫ x in (-1:ℝ)..1, latticeModel.integrand d m w x):ℝ) := by
    rw [← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (by norm_num)]
    exact fun _ hx => hF hx
  have h := complex_physical_quadrature (d:=(d:ℂ)) (m:=(m:ℂ)) (w:=(w:ℂ)) (d₀:=d) (m₀:=m) (w₀:=w)
    ⟨H,by norm_num,by norm_num,by norm_num⟩
  rw [hi] at h
  simp_rw [hF (Gauss.node_in_unit_interval _)] at h
  simp only [← Complex.ofReal_mul,← Complex.ofReal_sum,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h
  simpa only [FiniteModel.finiteAction,sub_sub_sub_cancel_right] using h

end SphericalLogEnergy.Sector

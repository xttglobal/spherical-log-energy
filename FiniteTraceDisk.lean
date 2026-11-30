/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FiniteThetaDisk
import EllipseGeometry

noncomputable section
namespace SphericalLogEnergy.Sector
open Real

def analyticLogRadius (d θ : ℂ) := 2*(Complex.log d-Complex.log (Complex.cos θ))

def finiteTracePrimitive (s ell : ℂ) :=
  ell + Complex.log (finiteCosineC s/s) + Complex.log (finiteThetaC ((finiteCosineC s)^2))

def finiteTraceC (s ell : ℂ) :=
  -(finiteTracePrimitive s ell-finiteTracePrimitive radiusSq (log radiusSq:ℝ))+
    (π:ℂ)*(s-(radiusSq:ℝ))

def finiteTraceSlopeC (s : ℂ) :=
  let c := finiteCosineC s
  let t := finiteThetaC (c^2)
  (π:ℂ)-finiteCosineDerivC s*(c⁻¹+2*c*finiteThetaDerivC (c^2)/t)

theorem cosine_theta_band {s : ℂ} (hl : 0.036≤‖s‖) (hu : ‖s‖≤0.49) :
    0.036 ≤ ‖finiteCosineC s‖ ∧ ‖finiteCosineC s‖ ≤ 2.21 ∧
    0.9 ≤ (finiteThetaC ((finiteCosineC s)^2)).re ∧ ‖finiteThetaC ((finiteCosineC s)^2)‖ ≤ 1.2 := by
  have hs : 0<‖s‖ := by linarith
  obtain ⟨h₁,h₂⟩ := cosine_quotient_bound hl hu
  have hq := h₁.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  rw [norm_div,le_div_iff₀ hs,one_mul] at hq
  rw [norm_div,div_le_iff₀ hs] at h₂
  have hc : ‖finiteCosineC s‖≤2.21 := by linarith
  have hh : ‖(finiteCosineC s)^2‖ ≤ 5 := by
    rw [norm_pow]
    exact ((sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hc).trans (by norm_num)
  exact ⟨hl.trans hq,hc,finiteThetaC_bound hh⟩

theorem complex_log_bound {z : ℂ} {B : ℝ} (hp : 0<‖z‖) (hlo : ‖z‖⁻¹ ≤ B) (hhi : ‖z‖ ≤ B) :
    ‖Complex.log z‖ ≤ B+3.15 := by
  have h₁ := log_le_sub_one_of_pos hp
  have h₂ := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at h₂
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.log_re,Complex.log_im]
  linarith only [abs_le.mpr (show -B≤log ‖z‖ ∧ log ‖z‖≤B from ⟨by linarith,by linarith⟩),
    Complex.abs_arg_le_pi z,pi_lt_d2]

theorem primitive_bound {s ell : ℂ} (hl : 0.036≤‖s‖) (hu : ‖s‖≤0.49) :
    ‖finiteTracePrimitive s ell‖ ≤ ‖ell‖+13 := by
  obtain ⟨hq,hQ⟩ := cosine_quotient_bound hl hu
  have hq' := hq.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  obtain ⟨_,_,ht,hT⟩ := cosine_theta_band hl hu
  have ht' := ht.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hh₁ := complex_log_bound (by linarith : 0<‖finiteCosineC s/s‖)
    ((inv_le_one_of_one_le₀ hq').trans (by norm_num : (1:ℝ)≤4.5)) hQ
  have hi : ‖finiteThetaC ((finiteCosineC s)^2)‖⁻¹ ≤ 2 :=
    (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
  have hh₂ := complex_log_bound (by linarith : 0<‖finiteThetaC ((finiteCosineC s)^2)‖) hi (hT.trans (by norm_num))
  unfold finiteTracePrimitive
  apply (norm_add_le ..).trans
  linarith only [norm_add_le ell (Complex.log (finiteCosineC s/s)),hh₁,hh₂]

theorem traceC_bound {s ell : ℂ} (hl : 0.036≤‖s‖) (hu : ‖s‖≤0.49) (he : ‖ell‖≤26) :
    ‖finiteTraceC s ell‖ ≤ 65 := by
  have hR := radiusSq_bounds
  have hnr : ‖(radiusSq:ℂ)‖ = radiusSq := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith [hR.1])]
  have ha := primitive_bound (s:=(radiusSq:ℂ)) (ell:=(log radiusSq:ℝ)) (by rw [hnr]; linarith [hR.1])
    (by rw [hnr]; linarith [hR.2])
  have hr : ‖((log radiusSq:ℝ):ℂ)‖ ≤ 3 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (log_nonpos (by linarith [hR.1]) (by linarith [hR.2])),← log_inv]
    have hi : radiusSq⁻¹ ≤ 4 := (inv_le_comm₀ (by linarith [hR.1]) (by norm_num)).mpr (by linarith [hR.1])
    linarith [log_le_sub_one_of_pos (inv_pos.mpr (by linarith [hR.1] : 0<radiusSq))]
  have hh := norm_sub_le s (radiusSq:ℂ)
  rw [hnr] at hh
  have hq : ‖s-(radiusSq:ℂ)‖ ≤ 1 := by linarith [hR.2]
  unfold finiteTraceC
  apply (norm_add_le ..).trans
  rw [norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos]
  linarith only [norm_sub_le (finiteTracePrimitive s ell) (finiteTracePrimitive radiusSq (log radiusSq:ℝ)),
    primitive_bound (ell:=ell) hl hu,he,hr,ha,mul_le_mul pi_lt_d2.le hq (norm_nonneg _) (by norm_num)]

theorem traceSlopeC_bound {s : ℂ} (hl : 0.036≤‖s‖) (hu : ‖s‖≤0.49) : ‖finiteTraceSlopeC s‖ ≤ 350 := by
  obtain ⟨hc,hC,ht,hT⟩ := cosine_theta_band hl hu
  have ht' := ht.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hi : ‖finiteCosineC s‖⁻¹ ≤ 28 := (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
  have hp := finiteThetaDerivC_bound (z:=(finiteCosineC s)^2) (by
    rw [norm_pow]; exact ((sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hC).trans (by norm_num))
  have hd := finiteCosineDerivC_bound hu
  let c := finiteCosineC s
  let p := finiteThetaDerivC (c^2)
  let t := finiteThetaC (c^2)
  have hratio : ‖2*c*p/t‖ ≤ 0.13 := by
    rw [norm_div,norm_mul,norm_mul,div_le_iff₀ (by linarith : 0<‖t‖)]
    norm_num
    have hh := mul_le_mul hC hp (norm_nonneg _) (by norm_num)
    dsimp [p,t,c] at *; nlinarith only [hh,ht']
  have hsum : ‖c⁻¹+2*c*p/t‖ ≤ 28.13 := by apply (norm_add_le ..).trans; rw [norm_inv]; linarith
  change ‖(π:ℂ)-finiteCosineDerivC s*(c⁻¹+2*c*p/t)‖ ≤ _
  apply (norm_sub_le ..).trans
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos,norm_mul]
  linarith only [mul_le_mul hd hsum (norm_nonneg _) (by norm_num),pi_lt_d2]

end SphericalLogEnergy.Sector

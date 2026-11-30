/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Calibration
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

noncomputable section

namespace SphericalLogEnergy

open Real Set Filter MeasureTheory
open scoped Topology

/-- The Green kernel for a site at the north pole in the area coordinate
t = cos φ. Longitude integration supplies the factor 2π. -/
def meridianKernel (t : ℝ) := -log (sqrt (2-2*t))

theorem meridianKernel_hasDerivAt {t : ℝ} (ht : t < 1) :
    HasDerivAt meridianKernel (1/(2*(1-t))) t := by
  have h : (fun t : ℝ => -log (2-2*t)/2) =ᶠ[𝓝 t] meridianKernel := by
    filter_upwards [gt_mem_nhds ht] with s hs
    unfold meridianKernel
    rw [log_sqrt (by linarith)]
    ring
  have hd := (((hasDerivAt_id t).const_mul (2:ℝ)).const_sub 2).log (by dsimp; linarith)
  apply (hd.neg.div_const 2).congr_of_eventuallyEq h.symm |>.congr_deriv
  dsimp
  field_simp
  <;> ring

theorem meridian_flux {t : ℝ} (ht : t < 1) :
    (1-t^2)*deriv meridianKernel t = (1+t)/2 := by
  rw [(meridianKernel_hasDerivAt ht).deriv]
  field_simp [show 1-t ≠ 0 by linarith]
  <;> ring

theorem meridian_laplacian {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun s => (1-s^2)*deriv meridianKernel s) (1/2) t := by
  apply (((hasDerivAt_id t).const_add 1).div_const 2).congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds ht] with s hs using meridian_flux hs

/-- Integration by parts on a meridian gives the point mass at t=1 and
the uniform background. The endpoint value of deriv meridianKernel is
irrelevant for the integral. -/
theorem meridian_weak_green (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) :
    (∫ t in (-1:ℝ)..1, (1-t^2)*deriv meridianKernel t*deriv f t) =
    f 1 - (∫ t in (-1:ℝ)..1, f t)/2 := by
  have hD := hf.differentiable (by norm_num)
  have hcont := hf.continuous
  have hd := hf.continuous_deriv (by norm_num)
  let F := fun t : ℝ => (1+t)/2*f t
  have hF (t : ℝ) : HasDerivAt F ((1/2)*f t+(1+t)/2*deriv f t) t :=
    (((hasDerivAt_id t).const_add 1).div_const 2).mul (hD t).hasDerivAt
  have hfund := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1:ℝ)) (b := 1)
    (fun t _ => hF t) ((by fun_prop : Continuous
      (fun t : ℝ => (1/2)*f t+(1+t)/2*deriv f t)).intervalIntegrable ..)
  rw [intervalIntegral.integral_add (f := fun t : ℝ => (1/2)*f t)
    (g := fun t : ℝ => (1+t)/2*deriv f t) ((continuous_const.mul hcont).intervalIntegrable ..)
    ((by fun_prop : Continuous (fun t : ℝ => (1+t)/2*deriv f t)).intervalIntegrable ..),
    intervalIntegral.integral_const_mul] at hfund
  have he : (∫ t in (-1:ℝ)..1, (1-t^2)*deriv meridianKernel t*deriv f t) =
      ∫ t in (-1:ℝ)..1, (1+t)/2*deriv f t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne (1:ℝ)] with t hne ht
    have hlt : t < 1 := lt_of_le_of_ne (by simpa using ht.2) hne
    rw [meridian_flux hlt]
  rw [he]
  norm_num [F] at hfund
  linarith

/-- Renormalization of one singularity for a removed cap of chord ε. -/
theorem meridian_dirichlet_cutoff {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 2) :
    (∫ t in (-1:ℝ)..(1-ε^2/2), (1-t^2)*(deriv meridianKernel t)^2) =
    log 2 - log ε - 1/2 + ε^2/8 := by
  let b := 1-ε^2/2
  have hb : b < 1 := by dsimp [b]; nlinarith [sq_pos_of_pos hε]
  have hab : -1 ≤ b := by dsimp [b]; nlinarith [sq_nonneg (2-ε), mul_nonneg (sub_nonneg.mpr hε') hε.le]
  let F := fun t : ℝ => -t/4-log (1-t)/2
  have hF (t : ℝ) (ht : t ∈ uIcc (-1:ℝ) b) :
      HasDerivAt F ((1-t^2)*(deriv meridianKernel t)^2) t := by
    rw [uIcc_of_le hab] at ht
    have hlt := ht.2.trans_lt hb
    have hd := ((hasDerivAt_id t).neg.div_const 4).sub
      ((((hasDerivAt_id t).const_sub 1).log (by dsimp; linarith)).div_const 2)
    apply hd.congr_deriv
    rw [(meridianKernel_hasDerivAt hlt).deriv]
    dsimp
    field_simp [show 1-t ≠ 0 by linarith]
    <;> ring
  have hi : IntervalIntegrable (fun t => (1-t^2)*(deriv meridianKernel t)^2) volume (-1) b := by
    apply ContinuousOn.intervalIntegrable
    apply (show ContinuousOn (fun t : ℝ => (1-t^2)*(1/(2*(1-t)))^2) (uIcc (-1:ℝ) b) by
      apply ContinuousOn.mul (by fun_prop)
      apply ContinuousOn.pow
      exact continuousOn_const.div (by fun_prop) (fun t ht => by
        rw [uIcc_of_le hab] at ht
        have := ht.2.trans_lt hb
        positivity)) |>.congr
    intro t ht
    rw [uIcc_of_le hab] at ht
    dsimp only
    rw [(meridianKernel_hasDerivAt (ht.2.trans_lt hb)).deriv]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hi]
  dsimp [F,b]
  rw [show 1-(1-ε^2/2) = ε^2/2 by ring, log_div (by positivity) (by norm_num), log_pow]
  norm_num
  <;> ring


def polarKernel (φ : ℝ) := meridianKernel (cos φ)

theorem polar_flux {φ : ℝ} (hφ : φ ∈ Ioo 0 π) :
    sin φ*deriv polarKernel φ = -(1+cos φ)/2 := by
  have hcos : cos φ < 1 := by
    simpa using cos_lt_cos_of_nonneg_of_le_pi (le_refl (0:ℝ)) hφ.2.le hφ.1
  have hd := (meridianKernel_hasDerivAt hcos).comp φ (hasDerivAt_cos φ)
  change sin φ * deriv (meridianKernel ∘ cos) φ = _
  rw [hd.deriv]
  field_simp [sub_ne_zero.mpr hcos.ne']
  nlinarith only [sin_sq_add_cos_sq φ]

/-- Absolute continuity along the meridian allows a trial to have derivative
jumps at the interfaces of neighboring sectors. -/
theorem polar_weak_green (f : ℝ → ℝ) (hf : AbsolutelyContinuousOnInterval f 0 π) :
    (∫ φ in (0:ℝ)..π, sin φ*deriv polarKernel φ*deriv f φ) =
      f 0-(∫ φ in (0:ℝ)..π, sin φ*f φ)/2 := by
  let a := fun φ : ℝ => -(1+cos φ)/2
  have ha (φ : ℝ) : HasDerivAt a (sin φ/2) φ := by
    apply (((hasDerivAt_cos φ).const_add 1).neg.div_const 2).congr_deriv
    ring
  have hac : AbsolutelyContinuousOnInterval a 0 π := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    dsimp only [a]
    fun_prop
  have he : (∫ φ in (0:ℝ)..π, sin φ*deriv polarKernel φ*deriv f φ) =
      ∫ φ in (0:ℝ)..π, a φ*deriv f φ := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne π] with φ hn hφ
    rw [uIoc_of_le pi_pos.le] at hφ
    rw [polar_flux ⟨hφ.1, lt_of_le_of_ne hφ.2 hn⟩]
  rw [he,hac.integral_mul_deriv_eq_deriv_mul hf]
  simp_rw [(ha _).deriv,show ∀ φ : ℝ, sin φ/2*f φ = (1/2)*(sin φ*f φ) by intro φ; ring]
  rw [intervalIntegral.integral_const_mul]
  norm_num [a]
  <;> ring

end SphericalLogEnergy

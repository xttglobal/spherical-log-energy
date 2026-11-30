/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CoarseTrialBounds
import HarmonicCurvature
import PressureTruncation

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Triangular Filter Topology Set

private theorem inr_pos : 0< inradius := by unfold inradius spacing; positivity
private theorem inr_lt_clip : inradius < clipRadius := by
  rw [inradius_halfEdge,halfEdge]
  have h : sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  nlinarith [mul_pos (by linarith : 0<2-sqrt 3) (by linarith [radius_enclosure.1] : 0<clipRadius)]

def axisPotential (x : ℝ) := thetaPotential (x:ℂ)
def axisSlope (x : ℝ) := -1/x+π*x+(harmonicSlope (x:ℂ)).re

theorem axis_hasDerivAt {x : ℝ} (hx : 0<x) (hR : x<clipRadius) : HasDerivAt axisPotential (axisSlope x) x := by
  have hH : HasDerivAt harmonicField (harmonicSlope (x:ℂ)) (x:ℂ) :=
    complexHarmonic_hasDerivAt (by simpa [abs_of_pos hx] using hR)
  have h := ((((hasDerivAt_const x etaConstant).sub (hasDerivAt_log hx.ne')).add
    (((hasDerivAt_pow 2 x).const_mul π).div_const 2)).add hH.real_of_complex)
  apply (h.congr_deriv (by dsimp [axisSlope]; ring)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx hR] with t ht
  simpa [axisPotential,abs_of_pos ht.1] using thetaPotential_in_clip (z:=(t:ℂ)) (by simpa [abs_of_pos ht.1] using ht.2.le)
    (by exact_mod_cast ht.1.ne')

private theorem harmonicField_even (z : ℂ) : harmonicField (-z) = harmonicField z := by
  apply tsum_congr; intro k
  unfold complexHarmonicTerm
  rw [(show Even (6*(k+1)) from ⟨3*(k+1),by omega⟩).neg_pow]

private theorem axis_even {x : ℝ} (hx : 0<x) (hR : x≤clipRadius) : axisPotential (-x) = axisPotential x := by
  have hz : ‖(x:ℂ)‖≤clipRadius := by simpa [abs_of_pos hx] using hR
  have hn : (x:ℂ)≠0 := by exact_mod_cast hx.ne'
  unfold axisPotential
  rw [Complex.ofReal_neg,thetaPotential_in_clip (by simpa using hz : ‖-(x:ℂ)‖ ≤ _) (neg_ne_zero.mpr hn),
    thetaPotential_in_clip hz hn,norm_neg,harmonicField_even]

theorem axisSlope_inradius : axisSlope inradius = 0 := by
  let g (t : ℝ) := axisPotential (inradius+t)
  have he : (fun t : ℝ => g (-t)) =ᶠ[𝓝 0] g := by
    have hn : ∀ᶠ t : ℝ in 𝓝 0, inradius+t ∈ Ioo 0 clipRadius :=
      (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds (by simpa using inr_pos) (by simpa using inr_lt_clip))
    filter_upwards [hn] with t ht
    have hp := thetaPotential_periodic (-((inradius+t:ℝ):ℂ))
    have ha : -((inradius+t:ℝ):ℂ)+(spacing:ℂ)=((inradius+ -t:ℝ):ℂ) := by unfold inradius; push_cast; ring
    rw [ha] at hp
    exact hp.trans (by simpa [axisPotential,g] using axis_even ht.1 ht.2.le)
  have hd : HasDerivAt g (axisSlope inradius) 0 := by
    have H : HasDerivAt axisPotential (axisSlope inradius) (inradius+id (0:ℝ)) := by
      simpa using axis_hasDerivAt inr_pos inr_lt_clip
    simpa [g,Function.comp_def] using (H.comp 0 ((hasDerivAt_id (0:ℝ)).const_add inradius))
  have hs := he.deriv_eq
  rw [deriv_comp_neg,neg_zero,hd.deriv] at hs
  linarith

theorem axisSlope_variation {x : ℝ} (hx : 0.07≤x) (hxd : x≤ inradius) :
    |axisSlope x| ≤ 50*(inradius-x) := by
  have hx₀ : 0<x := by linarith
  have hd : 0.53< inradius := by
    have hs : (1.73:ℝ)<sqrt 3 := (lt_sqrt (by norm_num)).mpr (by norm_num)
    rw [inradius_halfEdge,halfEdge]; nlinarith [mul_le_mul hs.le radius_enclosure.1 (by norm_num) (sqrt_nonneg _)]
  have hr := harmonicSlope_lipschitz (z:=(x:ℂ)) (w:=(inradius:ℂ))
    (by simpa [abs_of_pos hx₀] using hxd.trans_lt inr_lt_clip)
    (by simpa [abs_of_pos inr_pos] using inr_lt_clip)
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hxd)] at hr
  have hRe := (Complex.abs_re_le_norm (harmonicSlope (x:ℂ)-harmonicSlope (inradius:ℂ))).trans hr
  rw [Complex.sub_re] at hRe
  have hdx : 1/(x*inradius) ≤ 28 := by
    apply (div_le_iff₀ (mul_pos hx₀ inr_pos)).mpr
    nlinarith [mul_le_mul hx hd.le (by norm_num) hx₀.le]
  have he : axisSlope x = -(inradius-x)/(x*inradius)-π*(inradius-x)+
       ((harmonicSlope (x:ℂ)).re-(harmonicSlope (inradius:ℂ)).re) := by
    have hc := axisSlope_inradius
    unfold axisSlope at hc ⊢
    field_simp [hx₀.ne',inr_pos.ne'] at hc ⊢
    linear_combination x*hc
  rw [he]
  have hf : |-(inradius-x)/(x*inradius)| ≤ 28*(inradius-x) := by
    rw [abs_div,abs_neg,abs_of_nonneg (sub_nonneg.mpr hxd),abs_of_pos (mul_pos hx₀ inr_pos)]
    simpa only [div_eq_mul_inv,one_mul,mul_one,mul_comm] using mul_le_mul_of_nonneg_right hdx (sub_nonneg.mpr hxd)
  have hg : |π*(inradius-x)| ≤ 3.15*(inradius-x) := by
    rw [abs_mul,abs_of_pos pi_pos,abs_of_nonneg (sub_nonneg.mpr hxd)]
    exact mul_le_mul_of_nonneg_right pi_lt_d2.le (sub_nonneg.mpr hxd)
  apply (abs_add_le ..).trans
  linarith only [abs_sub (-(inradius-x)/(x*inradius)) (π*(inradius-x)),hf,hg,hRe,sub_nonneg.mpr hxd]

end SphericalLogEnergy.Sector

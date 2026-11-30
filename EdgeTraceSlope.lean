/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ContinuedEdgeBounds
import SectorEdgeRegularity

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Triangular Set Filter Topology

private theorem inr_pos : 0 < inradius := by unfold inradius spacing; positivity
private theorem inr_lower : (1/2:ℝ) < inradius := by
  rw [inradius_halfEdge,halfEdge]
  have h : (1.7:ℝ) ≤ sqrt 3 := le_sqrt_of_sq_le (by norm_num)
  nlinarith [mul_le_mul h radius_enclosure.1 (by norm_num) (sqrt_nonneg 3)]

private theorem inr_clip : inradius < clipRadius := by
  rw [inradius_halfEdge,halfEdge]
  have hs : sqrt 3 < 2 := (sqrt_lt' (by norm_num)).mpr (by norm_num)
  nlinarith [mul_pos (sub_pos.mpr hs) (by linarith [radius_enclosure.1] : 0 < clipRadius)]

private theorem axisSlope_real (v : ℝ) : (harmonicSlope (v:ℂ)).im = 0 := by
  let f (k : ℕ) := ((6*(k+1):ℕ):ℝ)*latticeHarmonic (6*(k+1))*v^(6*(k+1)-1)
  have h : harmonicSlope (v:ℂ) = (∑' k,f k:ℝ) := by
    rw [Complex.ofReal_tsum]
    apply tsum_congr; intro k
    simp only [f,complexHarmonicDerivative,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow]
  rw [h,Complex.ofReal_im]

private theorem upper_slope {t : ℝ} (ht : 0 < t) (hT : t < halfEdge) : |edgeFullSlope t| ≤ 26*t := by
  have hR := edgeCoordinate_lt_clip (by rwa [abs_of_pos ht] : |t| < clipRadius/2)
  have hD : ‖(inradius:ℂ)‖ < clipRadius := by simpa [abs_of_pos inr_pos] using inr_clip
  have h := harmonicSlope_lipschitz hR hD
  have he : edgeCoordinate t-(inradius:ℂ)=(t:ℂ)*Complex.I := by apply Complex.ext <;> simp [edgeCoordinate]
  rw [he,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] at h
  have h' := (Complex.abs_im_le_norm (harmonicSlope (edgeCoordinate t)-harmonicSlope (inradius:ℂ))).trans h
  rw [Complex.sub_im,axisSlope_real,sub_zero] at h'
  have hd : 0 < inradius^2+t^2 := by positivity [inr_pos]
  have hi : 1/(inradius^2+t^2) ≤ 4 := (div_le_iff₀ hd).mpr (by nlinarith [inr_lower,sq_nonneg (inradius-1/2),sq_nonneg t])
  have hdiv : |t/(inradius^2+t^2)| ≤ 4*t := by
    rw [abs_div,abs_of_pos ht,abs_of_pos hd]
    simpa only [div_eq_mul_inv,one_mul,mul_comm,mul_one] using mul_le_mul_of_nonneg_right hi ht.le
  have hπ : |π*t| ≤ 3.15*t := by rw [abs_mul,abs_of_pos pi_pos,abs_of_pos ht]; exact mul_le_mul_of_nonneg_right pi_lt_d2.le ht.le
  unfold edgeFullSlope
  rw [Complex.mul_I_re]
  apply (abs_add_le ..).trans
  rw [abs_neg]
  linarith only [abs_sub (π*t) (t/(inradius^2+t^2)),hdiv,hπ,h',ht]

private theorem ref_deriv {t : ℝ} (ht : |t| < halfEdge) : HasDerivAt referenceEdge (edgeFullSlope t) t := by
  have he : referenceEdge =ᶠ[𝓝 t] (fun u => -log (inradius^2+u^2)/2+π*(inradius^2+u^2)/2+coreShift+
      (harmonicField (edgeCoordinate u)).re) := by
    filter_upwards [continuous_abs.continuousAt.preimage_mem_nhds (Iio_mem_nhds ht)] with u hu
    exact referenceEdge_series (edgeCoordinate_lt_clip hu).le
  have hden : inradius^2+t^2 ≠ 0 := by positivity [inr_pos]
  have hc := (edgeHarmonic_derivative (edgeCoordinate_lt_clip ht)).differentiableAt
  have hf : DifferentiableAt ℝ referenceEdge t := by
    apply DifferentiableAt.congr_of_eventuallyEq _ he
    fun_prop (disch := exact hden)
  exact hf.hasDerivAt.congr_deriv (referenceEdge_derivative ht)

private theorem upper_radial {r : ℝ} (hd : inradius < r) (hR : r < clipRadius) :
    |deriv edgeTrace r| ≤ 200*r := by
  let t := sqrt (r^2-inradius^2)
  have hr := inr_pos.trans hd
  have hdif : 0 < r^2-inradius^2 := by nlinarith [mul_pos (sub_pos.mpr hd) (add_pos hr inr_pos)]
  have ht : 0 < t := sqrt_pos.mpr hdif
  have hT : t < halfEdge := by
    apply (sqrt_lt' (by unfold halfEdge; linarith [radius_enclosure.1])).mpr
    have h := (sq_lt_sq₀ hr.le (by linarith [radius_enclosure.1])).mpr hR
    rw [inradius_halfEdge,mul_pow,sq_sqrt (by norm_num)]
    unfold halfEdge; nlinarith
  have H : HasDerivAt (fun s : ℝ => sqrt (s^2-inradius^2)) (r/t) r := by
    have h' := ((hasDerivAt_pow 2 r).sub_const (inradius^2)).sqrt hdif.ne'
    apply h'.congr_deriv; dsimp [t]; ring
  have hd' := (ref_deriv (by rwa [abs_of_pos ht] : |t| < halfEdge)).comp r H
  have he : edgeTrace =ᶠ[𝓝 r] (fun s => referenceEdge (sqrt (s^2-inradius^2))) := by
    filter_upwards [lt_mem_nhds hd] with s hs
    simp [edgeTrace,hs.le]
  have he' : deriv (fun s => referenceEdge (sqrt (s^2-inradius^2))) r = edgeFullSlope t*(r/t) := hd'.deriv
  rw [he.deriv_eq,he',abs_mul,abs_div,abs_of_pos hr,abs_of_pos ht]
  have hh := mul_le_mul_of_nonneg_right (upper_slope ht hT) (div_nonneg hr.le ht.le)
  calc
    _ ≤ (26*t)*(r/t) := hh
    _ = 26*r := by field_simp [ht.ne']
    _ ≤ _ := by linarith

private theorem lower_radial {r : ℝ} (hr₀ : 1/sqrt π/2 ≤ r) (hd : r < inradius) :
    |deriv edgeTrace r| ≤ 200*r := by
  let s := sqrt (inradius^2-r^2)
  let x := inradius-s
  have hr : 0 < r := lt_of_lt_of_le (by positivity) hr₀
  have hdiff : 0 < inradius^2-r^2 := by nlinarith [mul_pos (sub_pos.mpr hd) (add_pos hr inr_pos)]
  have hs : 0 < s := sqrt_pos.mpr hdiff
  have hx : 0 < x := sub_pos.mpr ((sqrt_lt' inr_pos).mpr (by nlinarith [sq_pos_of_pos hr]))
  have Hx : x ≤ inradius := sub_le_self _ hs.le
  have he := (coarse_edgePoint hr₀ (hd.trans inr_clip).le).1
  rw [edgePoint,if_neg (not_le.mpr hd)] at he
  change 7/100 ≤ ‖(x:ℂ)‖ at he
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx] at he
  have hx' : 0.07 ≤ x := by linarith
  have hq : HasDerivAt (fun v : ℝ => inradius^2-v^2) (-(2*r)) r := by
    simpa using (hasDerivAt_pow 2 r).const_sub (inradius^2)
  have hc : HasDerivAt (fun v : ℝ => inradius-sqrt (inradius^2-v^2)) (r/s) r := by
    apply ((hq.sqrt hdiff.ne').const_sub inradius).congr_deriv
    dsimp [s]; ring
  have h := ((((axis_hasDerivAt hx (Hx.trans_lt inr_clip)).comp r hc).sub (hq.const_mul π)).sub_const vertexValue)
  have eqn : edgeTrace =ᶠ[𝓝 r] (fun v => axisPotential (inradius-sqrt (inradius^2-v^2))-π*(inradius^2-v^2)-vertexValue) := by
    filter_upwards [gt_mem_nhds hd] with v hv
    simp [edgeTrace,not_le.mpr hv,axisPotential]
  have hz : deriv edgeTrace r = axisSlope x*(r/s)+2*π*r := by
    rw [eqn.deriv_eq]
    convert h.deriv using 1 <;> first | rfl | ring
  have ha := axisSlope_variation hx' Hx
  rw [show inradius-x=s by dsimp [x]; ring] at ha
  have hb : |axisSlope x*(r/s)| ≤ 50*r := by
    rw [abs_mul,abs_div,abs_of_pos hr,abs_of_pos hs]
    exact (mul_le_mul_of_nonneg_right ha (div_nonneg hr.le hs.le)).trans_eq (by field_simp [hs.ne'])
  rw [hz]
  apply (abs_add_le ..).trans
  rw [abs_of_nonneg (show 0≤2*π*r by positivity)]
  linarith only [hb,mul_le_mul_of_nonneg_right pi_lt_d2.le hr.le,hr]

theorem edgeTrace_radial_bound {r : ℝ} (hr : 1/sqrt π/2 ≤ r) (hR : r ≤ clipRadius) :
    |deriv edgeTrace r| ≤ 200*r := by
  by_cases hd : r < inradius
  · exact lower_radial hr hd
  let F (v : ℝ) := |deriv edgeTrace v|-200*v
  have hf : MapsTo F (Ioo inradius clipRadius) (Iic 0) := fun v hv => sub_nonpos.mpr (upper_radial hv.1 hv.2)
  have hs : clipRadius < spacing := by
    have h := inr_lower
    unfold inradius at h
    linarith [radius_enclosure.2]
  have hc : ContinuousOn F (Icc inradius clipRadius) := by
    intro v hv
    have H := edgeTrace_smoothAt (inr_pos.trans_le hv.1) (hv.2.trans_lt hs)
    have hv' : ContinuousAt (deriv edgeTrace) v := (H.derivWithin (m:=0) (by simp)).continuousAt
    exact (hv'.abs.sub (continuousAt_const.mul continuousAt_id)).continuousWithinAt
  have hn := hf.closure_of_continuousOn (by rwa [closure_Ioo inr_clip.ne])
  rw [closure_Ioo inr_clip.ne,isClosed_Iic.closure_eq] at hn
  exact sub_nonpos.mp (hn ⟨le_of_not_gt hd,hR⟩)

end SphericalLogEnergy.Sector

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

noncomputable section
namespace SphericalLogEnergy.Latitude
open Real Set MeasureTheory

/-- The averaged chord kernel leaves the binary entropy with this sign. -/
def stripEntropy (x : ℝ) := x*log x+(1-x)*log (1-x)

theorem continuous_stripEntropy : Continuous stripEntropy := continuous_mul_log.add
  (continuous_mul_log.comp (continuous_const.sub continuous_id))

theorem stripEntropy_integral : ∫ x in (0:ℝ)..1, stripEntropy x = -(1/2:ℝ) := by
  let f := fun x : ℝ => x*log x
  let F := fun x : ℝ => x*f x/2 - x^2/4
  have cv : Continuous f := continuous_mul_log
  have cf : Continuous F := ((continuous_id.mul cv).div_const 2).sub ((continuous_id.pow 2).div_const 4)
  have der (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt F (f x) x := by
    apply ((((hasDerivAt_id x).mul (hasDerivAt_mul_log hx.1.ne')).div_const 2).sub
      ((hasDerivAt_pow 2 x).div_const 4)).congr_deriv
    simp only [id_eq,f]; ring
  have first := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one cf.continuousOn der
    (cv.intervalIntegrable 0 1)
  have flip := intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=1) f 1
  change (∫ x in 0..1, f x + f (1-x)) = _
  rw [intervalIntegral.integral_add (g:=fun x => f (1-x)) (cv.intervalIntegrable ..)
    ((cv.comp (continuous_const.sub continuous_id)).intervalIntegrable ..),flip,sub_self,sub_zero,first]
  norm_num [F,f]

private theorem concave_midpoint_integral {f : ℝ → ℝ} {a b : ℝ} (hab : a≤b)
    (hf : Continuous f) (hc : ConcaveOn ℝ (Icc a b) f) :
    (∫ t in a..b, f t) ≤ (b-a)*f ((a+b)/2) := by
  have pt (t : ℝ) (ht : t ∈ Icc a b) : f t + f (a+b-t) ≤ 2*f ((a+b)/2) := by
    have h := hc.2 ht (show a+b-t ∈ Icc a b from ⟨by linarith [ht.2],by linarith [ht.1]⟩)
      (by norm_num : (0:ℝ)≤1/2) (by norm_num : (0:ℝ)≤1/2) (by norm_num)
    simp only [smul_eq_mul] at h
    rw [show (1/2:ℝ)*t+1/2*(a+b-t)=(a+b)/2 by ring] at h
    linarith
  have flip := intervalIntegral.integral_comp_sub_left (a:=a) (b:=b) f (a+b)
  rw [show a+b-b=a by ring,show a+b-a=b by ring] at flip
  have hh : Continuous (fun t : ℝ => f (a+b-t)) := hf.comp (continuous_const.sub continuous_id)
  have sumcv : Continuous (fun t => f t + f (a+b-t)) := hf.add hh
  have h := intervalIntegral.integral_mono_on (μ:=volume) (f:=fun t => f t+f (a+b-t)) (g:=fun _ => 2*f ((a+b)/2)) hab
    (sumcv.intervalIntegrable a b) (continuous_const.intervalIntegrable a b) pt
  rw [intervalIntegral.integral_add (hf.intervalIntegrable a b) (hh.intervalIntegrable a b),flip,intervalIntegral.integral_const,
    smul_eq_mul] at h
  linarith

private theorem entropy_derivative {x : ℝ} (hx : 0<x) (hx' : x<1) :
    HasDerivAt stripEntropy (log x-log (1-x)) x := by
  apply ((hasDerivAt_mul_log hx.ne').add ((hasDerivAt_mul_log (sub_pos.mpr hx').ne').comp x
    ((hasDerivAt_id x).const_sub 1))).congr_deriv
  ring

/-- Sharp midpoint quadrature bias on an interior strip. The curvature bound c
is applied before integration, producing the factor 1/24. -/
theorem strip_midpoint_upper_of_curvature {a b c : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤1)
    (curvature : ∀ x ∈ Ioo a b, 1/(x*(1-x)) ≤ c) :
    (∫ x in a..b, stripEntropy x) - (b-a)*stripEntropy ((a+b)/2) ≤ c*(b-a)^3/24 := by
  let g (x : ℝ) := stripEntropy x - (c/2)*x^2
  let g' (x : ℝ) := log x-log (1-x)-c*x
  have cv : Continuous g := continuous_stripEntropy.sub ((continuous_id.pow 2).const_mul _)
  have h₁ (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt g (g' x) x := by
    apply ((entropy_derivative (ha.trans_lt hx.1) (hx.2.trans_le hb)).sub ((hasDerivAt_pow 2 x).const_mul (c/2))).congr_deriv
    dsimp only [g']; ring
  have h₂ (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt g' (1/(x*(1-x))-c) x := by
    have x0 := (ha.trans_lt hx.1).ne'
    have x1 := (sub_pos.mpr (hx.2.trans_le hb)).ne'
    apply (((hasDerivAt_log x0).sub (((hasDerivAt_id x).const_sub 1).log x1)).sub
      ((hasDerivAt_id x).const_mul c)).congr_deriv
    simp only [id_eq]; field_simp [x0,x1]; ring
  have conc : ConcaveOn ℝ (Icc a b) g := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (f':=g') (f'':=fun x => 1/(x*(1-x))-c) (convex_Icc a b) cv.continuousOn
    · rw [interior_Icc]; exact fun x hx => (h₁ x hx).hasDerivWithinAt
    · rw [interior_Icc]; exact fun x hx => (h₂ x hx).hasDerivWithinAt
    · rw [interior_Icc]; exact fun x hx => sub_nonpos.mpr (curvature x hx)
  have h := concave_midpoint_integral hab cv conc
  dsimp only [g] at h
  rw [intervalIntegral.integral_sub (g:=fun t : ℝ => c/2*t^2) (continuous_stripEntropy.intervalIntegrable a b)
    (((continuous_id.pow 2).const_mul (c/2)).intervalIntegrable a b),intervalIntegral.integral_const_mul,
    integral_pow] at h
  linarith only [h]


theorem strip_midpoint_upper {a b c : ℝ} (ha : 0<a) (hab : a≤b) (hb : b<1)
    (curvature : ∀ x ∈ Ioo a b, 1/(x*(1-x)) ≤ c) :
    (∫ x in a..b, stripEntropy x) - (b-a)*stripEntropy ((a+b)/2) ≤ c*(b-a)^3/24 :=
  strip_midpoint_upper_of_curvature ha.le hab hb.le curvature

private theorem mul_log_tangent_upper {x y : ℝ} (hx : 0<x) (hy : 0≤y) :
    y*log y-x*log x-(log x+1)*(y-x) ≤ (y-x)^2/x := by
  rcases hy.eq_or_lt with h|h
  · subst y; field_simp; ring_nf; exact le_rfl
  · have est := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos h hx)) hy
    rw [log_div h.ne' hx.ne'] at est
    apply (le_div_iff₀ hx).mpr
    have sc := mul_le_mul_of_nonneg_right est hx.le
    have e : y*(y/x-1)*x=y^2-y*x := by field_simp
    rw [e] at sc
    linarith only [sc]

/-- A global tangent bound stays valid at both poles, where the second
derivative of the latitude entropy is unbounded. -/
theorem strip_entropy_tangent {x y : ℝ} (hx : 0<x) (hx' : x<1) (hy : 0≤y) (hy' : y≤1) :
    stripEntropy y ≤ stripEntropy x+(log x-log (1-x))*(y-x)+(y-x)^2/(x*(1-x)) := by
  have h₁ := mul_log_tangent_upper hx hy
  have h₂ := mul_log_tangent_upper (sub_pos.mpr hx') (sub_nonneg.mpr hy')
  have add : (y-x)^2/x+((1-y)-(1-x))^2/(1-x) = (y-x)^2/(x*(1-x)) := by
    field_simp [hx.ne',(sub_pos.mpr hx').ne']; ring
  unfold stripEntropy
  linarith only [h₁,h₂,add]

/-- An endpoint-safe midpoint bound for the odd-count polar rows. -/
theorem polar_midpoint_upper {a b : ℝ} (ha : 0≤a) (hab : a<b) (hb : b≤1) :
    let x := (a+b)/2
    (∫ t in a..b, stripEntropy t) - (b-a)*stripEntropy x ≤ (b-a)^3/(12*x*(1-x)) := by
  let x := (a+b)/2
  have x0 : 0<x := by dsimp [x]; linarith
  have x1 : x<1 := by dsimp [x]; linarith
  let L := log x-log (1-x)
  let K := (x*(1-x))⁻¹
  let F (t : ℝ) := (t-x)*stripEntropy x + L*(t-x)^2/2 + K*(t-x)^3/3
  let f (t : ℝ) := stripEntropy x+L*(t-x)+K*(t-x)^2
  have der (t : ℝ) : HasDerivAt F (f t) t := by
    have h := (hasDerivAt_id t).sub_const x
    apply (((h.mul_const (stripEntropy x)).add (((h.pow 2).const_mul L).div_const 2)).add
      (((h.pow 3).const_mul K).div_const 3)).congr_deriv
    dsimp only [f,id_eq]; ring
  have cf : Continuous f := by dsimp [f]; fun_prop
  have mon := intervalIntegral.integral_mono_on (μ:=volume) hab.le (continuous_stripEntropy.intervalIntegrable a b)
    (cf.intervalIntegrable a b) (fun t ht => (strip_entropy_tangent x0 x1 (ha.trans ht.1) (ht.2.trans hb)).trans_eq
      (show _ = f t by dsimp only [f,K,L]; ring))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => der t) (cf.intervalIntegrable ..)] at mon
  change _ - (b-a)*stripEntropy x ≤ _
  have val : F b-F a-(b-a)*stripEntropy x = (b-a)^3/(12*x*(1-x)) := by
    rw [show (b-a)^3/(12*x*(1-x)) = K*(b-a)^3/12 by
      dsimp only [K]; field_simp [x0.ne', (sub_pos.mpr x1).ne']]
    dsimp only [F]; rw [show b-x=(b-a)/2 by dsimp [x]; ring,
      show a-x= -(b-a)/2 by dsimp [x]; ring]; ring
  linarith only [mon,val]

end SphericalLogEnergy.Latitude

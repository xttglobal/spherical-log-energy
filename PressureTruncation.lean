/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PolarHarmonicBounds
import VertexCalibration

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Triangular Finset Set MeasureTheory

def halfEdge := clipRadius/2

private theorem half_pos : 0 < halfEdge := by unfold halfEdge clipRadius radiusSq; positivity
private theorem inr_pos : 0 < inradius := by unfold inradius spacing; positivity

theorem inradius_halfEdge : inradius = sqrt 3*halfEdge := by
  have h : inradius^2 = 3*halfEdge^2 := by
    rw [halfEdge,inradius,spacing,div_pow,div_pow,sq_sqrt (by positivity),clipRadius_sq,radiusSq]
    ring
  have he : (sqrt 3*halfEdge)^2 = 3*halfEdge^2 := by rw [mul_pow,sq_sqrt (by norm_num)]
  nlinarith only [h,he,half_pos,inr_pos,mul_pos (sqrt_pos.mpr (by norm_num : (0:ℝ)<3)) half_pos]

theorem edgeCoordinate_norm_le {t : ℝ} (ht : |t| ≤ halfEdge) : ‖edgeCoordinate t‖ ≤ clipRadius := by
  have h := (sq_le_sq₀ (abs_nonneg t) half_pos.le).mpr ht
  rw [sq_abs] at h
  have he := edgeCoordinate_sq t
  rw [inradius_halfEdge,mul_pow,sq_sqrt (by norm_num)] at he
  unfold halfEdge at *
  nlinarith [radius_enclosure.1,norm_nonneg (edgeCoordinate t)]

def finiteHarmonic (z : ℂ) := ∑ k ∈ range 12,complexHarmonicTerm k z
def finiteSlopeField (z : ℂ) := ∑ k ∈ range 12,complexHarmonicDerivative k z

theorem finiteHarmonic_error {z : ℂ} (hz : ‖z‖ ≤ clipRadius) :
    ‖harmonicField z - finiteHarmonic z‖ ≤ 1/10^19 := by
  let f (k : ℕ) := complexHarmonicTerm k z
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/27) (by norm_num : (1/27:ℝ)<1)).mul_left ((26/78)*(1/27:ℝ)^13)
  have hb (j : ℕ) : ‖f (j+12)‖ ≤ ((26/78)*(1/27:ℝ)^13)*(1/27)^j := by
    let n := 6*(j+12+1)
    have he := weighted_harmonic_bound (j+12) (norm_nonneg z) hz
    change |((n:ℝ)*latticeHarmonic n)*‖z‖^n| ≤ _ at he
    rw [mul_assoc,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_mul,abs_of_nonneg (pow_nonneg (norm_nonneg _) _),
      show j+12+1=13+j by omega,pow_add] at he
    have hn : (78:ℝ) ≤ n := by exact_mod_cast (show 78≤n by dsimp [n]; omega)
    have hh := (mul_le_mul_of_nonneg_right hn (mul_nonneg (abs_nonneg (latticeHarmonic n)) (pow_nonneg (norm_nonneg z) _))).trans he
    simp only [f,complexHarmonicTerm,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    change |latticeHarmonic n| *‖z‖^n ≤ _
    linarith
  exact (((hasSum_nat_add_iff' (f:=f) 12).mpr (complexHarmonic_summable hz).hasSum).norm_le_of_bounded hg hb).trans (by norm_num)

def edgeFiniteRaw (t : ℝ) :=
  -log (inradius^2+t^2)/2+π*(inradius^2+t^2)/2+(finiteHarmonic (edgeCoordinate t)).re

def edgeFiniteValue (t : ℝ) := edgeFiniteRaw t-edgeFiniteRaw halfEdge
def edgeFiniteSlope (t : ℝ) := π*t-t/(inradius^2+t^2)+((finiteSlopeField (edgeCoordinate t))*Complex.I).re
def edgeFullSlope (t : ℝ) := π*t-t/(inradius^2+t^2)+((harmonicSlope (edgeCoordinate t))*Complex.I).re

theorem edge_value_error {t : ℝ} (ht : |t|≤halfEdge) :
    |referenceEdge t - edgeFiniteValue t| ≤ 2/10^19 := by
  have H (v : ℝ) (hv : |v|≤halfEdge) : |referenceEdge v-(edgeFiniteRaw v+coreShift)| ≤ 1/10^19 := by
    rw [referenceEdge_series (edgeCoordinate_norm_le hv),edgeFiniteRaw]
    rw [show -log (inradius^2+v^2)/2+π*(inradius^2+v^2)/2+coreShift+(harmonicField (edgeCoordinate v)).re-
      (-log (inradius^2+v^2)/2+π*(inradius^2+v^2)/2+(finiteHarmonic (edgeCoordinate v)).re+coreShift) =
      (harmonicField (edgeCoordinate v)-finiteHarmonic (edgeCoordinate v)).re by rw [Complex.sub_re]; ring]
    exact (Complex.abs_re_le_norm _).trans (finiteHarmonic_error (edgeCoordinate_norm_le hv))
  have h₁ := H t ht
  have h₂ := H halfEdge (by simp [abs_of_pos half_pos])
  have hv : referenceEdge halfEdge = 0 := sub_self _
  rw [edgeFiniteValue,show referenceEdge t-(edgeFiniteRaw t-edgeFiniteRaw halfEdge) =
    (referenceEdge t-(edgeFiniteRaw t+coreShift))-
     (referenceEdge halfEdge-(edgeFiniteRaw halfEdge+coreShift)) by rw [hv]; ring]
  exact (abs_sub _ _).trans (by linarith)

theorem edge_slope_error {t : ℝ} (ht : |t|≤halfEdge) :
    |edgeFullSlope t-edgeFiniteSlope t| ≤ 1.08/10^17 := by
  rw [edgeFullSlope,edgeFiniteSlope,add_sub_add_left_eq_sub,← Complex.sub_re,← sub_mul]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,Complex.norm_I,mul_one]
  exact complexHarmonic_derivative_tail (edgeCoordinate_norm_le ht)

theorem edge_slope_bound {t : ℝ} (ht : |t|≤halfEdge) : |edgeFullSlope t| ≤ 6 := by
  have hR := radius_enclosure
  have hT : halfEdge≤0.311 := by unfold halfEdge; linarith [hR.2]
  have hin : (0.5:ℝ)< inradius := by
    rw [inradius_halfEdge]
    unfold halfEdge
    have hs : (1.7:ℝ) ≤ sqrt 3 := le_sqrt_of_sq_le (by norm_num)
    nlinarith [mul_le_mul hs hR.1 (by norm_num) (sqrt_nonneg 3)]
  have ha : |π*t| ≤ 1 := by
    rw [abs_mul,abs_of_pos pi_pos]
    exact (mul_le_mul pi_lt_d2.le (ht.trans hT) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hd : 0< inradius^2+t^2 := by positivity
  have hb : |t/(inradius^2+t^2)| ≤ 2 := by
    rw [abs_div,abs_of_pos hd,div_le_iff₀ hd]
    nlinarith [sq_nonneg t,ht.trans hT,sq_pos_of_pos (sub_pos.mpr hin)]
  have hc : |((harmonicSlope (edgeCoordinate t))*Complex.I).re| ≤ 2 := by
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul,Complex.norm_I,mul_one]
    apply (harmonicSlope_norm (edgeCoordinate_norm_le ht)).trans
    apply (div_le_iff₀ (by linarith [hR.1] : 0<clipRadius)).mpr
    linarith [hR.1]
  exact (abs_add_le ..).trans (by linarith only [abs_sub (π*t) (t/(inradius^2+t^2)),ha,hb,hc])

def finitePressure := (2/clipRadius)*(∫ t in (0:ℝ)..halfEdge,
    -2*edgeFiniteValue t-(edgeFiniteSlope t)^2/(2*π))

private theorem density_error {t : ℝ} (ht : |t| ≤ halfEdge) :
    |(-2*referenceEdge t-(edgeFullSlope t)^2/(2*π))-(-2*edgeFiniteValue t-(edgeFiniteSlope t)^2/(2*π))| ≤ 3/10^17 := by
  have he := edge_value_error ht
  have hd := edge_slope_error ht
  have hfull := edge_slope_bound ht
  have hsum : |edgeFullSlope t+edgeFiniteSlope t| ≤ 13 := by
    have h₂ := abs_sub_le (edgeFiniteSlope t) (edgeFullSlope t) 0
    simp only [sub_zero,abs_sub_comm (edgeFiniteSlope t)] at h₂
    linarith [abs_add_le (edgeFullSlope t) (edgeFiniteSlope t)]
  have h := mul_le_mul hd hsum (abs_nonneg _) (by norm_num)
  have hq : |(edgeFullSlope t-edgeFiniteSlope t)*(edgeFullSlope t+edgeFiniteSlope t)/(2*π)| ≤ 2.3/10^17 := by
    rw [abs_div,abs_mul,abs_of_pos (by positivity : 0<2*π),div_le_iff₀ (by positivity)]
    nlinarith [pi_gt_d2]
  rw [show (-2*referenceEdge t-(edgeFullSlope t)^2/(2*π))-(-2*edgeFiniteValue t-(edgeFiniteSlope t)^2/(2*π)) =
       (-2)*(referenceEdge t-edgeFiniteValue t)-(edgeFullSlope t-edgeFiniteSlope t)*(edgeFullSlope t+edgeFiniteSlope t)/(2*π) by ring]
  apply (abs_sub ..).trans
  rw [abs_mul]
  norm_num
  linarith

/-- The original pressure differs from its finite analytic edge integral by at most
three hundredths of a femtounit. Both terms use the potential measured from the vertex. -/
theorem finitePressure_error : |edgePressure-finitePressure| ≤ 3/10^17 := by
  let F (t : ℝ) := -2*referenceEdge t-(deriv referenceEdge t)^2/(2*π)
  let G (t : ℝ) := -2*edgeFiniteValue t-(edgeFiniteSlope t)^2/(2*π)
  have hden (t : ℝ) : 0< inradius^2+t^2 := by positivity [inr_pos]
  have hz : Continuous edgeCoordinate := by
    have he : edgeCoordinate = fun t : ℝ => (inradius:ℂ)+(t:ℂ)*Complex.I := by
      funext t; apply Complex.ext <;> simp [edgeCoordinate,Complex.mul_re,Complex.mul_im]
    rw [he]; fun_prop
  have hfin : Continuous finiteHarmonic := by unfold finiteHarmonic complexHarmonicTerm; fun_prop
  have hslope : Continuous finiteSlopeField := by unfold finiteSlopeField complexHarmonicDerivative; fun_prop
  have hG : Continuous G := by
    unfold G edgeFiniteValue edgeFiniteRaw edgeFiniteSlope
    fun_prop (disch := first | exact fun t => (hden t).ne' | exact (hden _).ne' | positivity)
  have hz' : Measurable (fun t : ℝ => (⟨inradius,t⟩:ℂ)) := hz.measurable
  have ht : Measurable thetaPotential := by
    have hθ := thetaRatio_differentiable.continuous.measurable
    unfold thetaPotential
    fun_prop
  have hRef : Measurable referenceEdge := (ht.comp hz').sub measurable_const
  have hF : Measurable F := by
    dsimp [F]
    exact (measurable_const.mul hRef).sub (((measurable_deriv referenceEdge).pow_const 2).div_const _)
  have he : ∀ᵐ t : ℝ, t ∈ uIoc 0 halfEdge → ‖F t-G t‖ ≤ 3/10^17 := by
    filter_upwards [volume.ae_ne halfEdge] with t hn ht
    rw [uIoc_of_le half_pos.le] at ht
    have hlt : |t| < halfEdge := by rw [abs_of_pos ht.1]; exact lt_of_le_of_ne ht.2 hn
    have hh := density_error hlt.le
    change |(-2*referenceEdge t-(deriv referenceEdge t)^2/(2*π))-G t| ≤ _
    rw [referenceEdge_derivative hlt]
    exact hh
  have hdiff : IntervalIntegrable (fun t => F t-G t) volume 0 halfEdge :=
    (intervalIntegrable_const (c:=(3/10^17:ℝ))).mono_fun'
      (hF.sub hG.measurable).aestronglyMeasurable ((ae_restrict_iff' measurableSet_uIoc).mpr he)
  have hf : IntervalIntegrable F volume 0 halfEdge := by
    simpa only [Pi.add_def,sub_add_cancel] using hdiff.add (hG.intervalIntegrable 0 halfEdge)
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const_ae he
  change |(2/clipRadius)*(∫ t in (0:ℝ)..halfEdge,F t)-(2/clipRadius)*(∫ t in (0:ℝ)..halfEdge,G t)| ≤ _
  rw [← mul_sub,← intervalIntegral.integral_sub hf (hG.intervalIntegrable ..),abs_mul,
    abs_of_pos (by exact div_pos (by norm_num) (by linarith [radius_enclosure.1]) : 0<2/clipRadius)]
  rw [sub_zero,abs_of_pos half_pos] at hh
  apply (mul_le_mul_of_nonneg_left hh (by positivity [radius_enclosure.1] : 0≤2/clipRadius)).trans
  unfold halfEdge
  have hr : clipRadius ≠ 0 := ne_of_gt (by linarith [radius_enclosure.1])
  field_simp [hr] <;> norm_num

end SphericalLogEnergy.Sector

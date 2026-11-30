/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PressurePolynomials
import PressureTruncation

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Triangular Finset Set MeasureTheory

private theorem half_pos : 0<halfEdge := by unfold halfEdge clipRadius radiusSq; positivity

def modeScale (k : ℕ) := latticeHarmonic (6*(k+1))*halfEdge^(6*(k+1))
def pressurePoly (u : ℝ) := ∑ k ∈ range 12, modeScale k*unitMode (3*(k+1)) u
def pressureSlopePoly (u : ℝ) := ∑ k ∈ range 12, modeScale k*unitSlope (3*(k+1)) u

theorem finiteField_pressurePoly (u : ℝ) : (finiteHarmonic (edgeCoordinate (halfEdge*u))).re = pressurePoly u := by
  have he : edgeCoordinate (halfEdge*u) = (halfEdge:ℂ)*(⟨sqrt 3,u⟩:ℂ) := by
    apply Complex.ext <;> simp [edgeCoordinate,Complex.mul_re,Complex.mul_im,inradius_halfEdge,mul_comm]
  rw [finiteHarmonic,Complex.re_sum]
  apply sum_congr rfl; intro k _
  rw [complexHarmonicTerm,he,mul_pow,← Complex.ofReal_pow,← mul_assoc,← Complex.ofReal_mul,Complex.re_ofReal_mul]
  have hx := unitMode_eq (3*(k+1)) u
  rw [show 2*(3*(k+1))=6*(k+1) by omega] at hx
  rw [hx]
  rfl

def pressureValueScaled (u : ℝ) :=
  -log (3+u^2)/2+log 4/2+π*halfEdge^2*(u^2-1)/2+pressurePoly u-pressurePoly 1

def pressureSlopeScaled (u : ℝ) :=
  -u/(3+u^2)+π*halfEdge^2*u+pressureSlopePoly u

theorem edgeFiniteValue_scaled (u : ℝ) : edgeFiniteValue (halfEdge*u) = pressureValueScaled u := by
  have he (t : ℝ) : inradius^2+(halfEdge*t)^2=halfEdge^2*(3+t^2) := by
    rw [inradius_halfEdge,mul_pow,sq_sqrt (by norm_num : (0:ℝ)≤3)]; ring
  simp only [edgeFiniteValue,edgeFiniteRaw]
  -- The common logarithm of the length scale drops out at the vertex.
  have hb : inradius^2+halfEdge^2=halfEdge^2*4 := by simpa only [mul_one,one_pow,show (3:ℝ)+1=4 by norm_num] using he 1
  rw [he,hb,log_mul (pow_ne_zero 2 half_pos.ne') (show 3+u^2≠0 by positivity),
    log_mul (pow_ne_zero 2 half_pos.ne') (by norm_num),finiteField_pressurePoly,
    show (finiteHarmonic (edgeCoordinate halfEdge)).re=pressurePoly 1 by simpa using finiteField_pressurePoly 1]
  unfold pressureValueScaled; ring

private theorem fieldDerivative (t : ℝ) : HasDerivAt (fun v => (finiteHarmonic (edgeCoordinate v)).re)
    ((finiteSlopeField (edgeCoordinate t))*Complex.I).re t := by
  let g (z : ℂ) := (inradius:ℂ)+z*Complex.I
  have he (u : ℝ) : g u = edgeCoordinate u := by apply Complex.ext <;> simp [g,edgeCoordinate]
  have hg : HasDerivAt g Complex.I (t:ℂ) := by simpa [g] using (((hasDerivAt_id (t:ℂ)).mul_const Complex.I).const_add (inradius:ℂ))
  have ht (k : ℕ) : HasDerivAt (complexHarmonicTerm k) (complexHarmonicDerivative k (g t)) (g t) := by
    convert ((hasDerivAt_pow (6*(k+1)) (g t)).const_mul (latticeHarmonic (6*(k+1)):ℂ)) using 1
    <;> first | rfl | (unfold complexHarmonicDerivative; ring)
  have hf : HasDerivAt finiteHarmonic (finiteSlopeField (g t)) (g t) := HasDerivAt.fun_sum fun k _ => ht k
  simpa only [Function.comp_def,he] using (hf.comp _ hg).real_of_complex

private theorem rawDerivative (t : ℝ) : HasDerivAt edgeFiniteRaw (edgeFiniteSlope t) t := by
  have hd : HasDerivAt (fun x : ℝ => inradius^2+x^2) (2*t) t := by
    simpa using ((hasDerivAt_pow 2 t).const_add (inradius^2))
  have h : 0 < inradius := by unfold inradius spacing; positivity
  have hl := (hd.log (show inradius^2+t^2≠0 by positivity)).neg.div_const 2
  convert (hl.add ((hd.const_mul π).div_const 2)).add (fieldDerivative t) using 1
  <;> first | rfl | (unfold edgeFiniteSlope; ring)

private theorem pressurePoly_derivative (u : ℝ) : HasDerivAt pressurePoly (pressureSlopePoly u) u :=
  HasDerivAt.fun_sum fun k _ => (unitMode_hasDerivAt (3*(k+1)) u).const_mul _

private theorem scaledDerivative (u : ℝ) : HasDerivAt pressureValueScaled (pressureSlopeScaled u) u := by
  have hd : HasDerivAt (fun x : ℝ => 3+x^2) (2*u) u := by simpa using ((hasDerivAt_pow 2 u).const_add 3)
  have hl := ((hd.log (by positivity)).neg.div_const 2).add_const (log 4/2)
  have hs := ((((hasDerivAt_pow 2 u).sub_const 1).const_mul (π*halfEdge^2)).div_const 2)
  convert (((hl.add hs).add (pressurePoly_derivative u)).sub_const (pressurePoly 1)) using 1
  <;> first | rfl | (unfold pressureSlopeScaled; ring)

theorem edgeFiniteSlope_scaled (u : ℝ) : edgeFiniteSlope (halfEdge*u) = pressureSlopeScaled u/halfEdge := by
  have h : HasDerivAt (fun x => edgeFiniteValue (halfEdge*x)) (edgeFiniteSlope (halfEdge*u)*halfEdge) u := by
    simpa only [edgeFiniteValue,Function.comp_def,id_eq,mul_one] using (((rawDerivative (halfEdge*u)).sub_const (edgeFiniteRaw halfEdge)).comp u
      ((hasDerivAt_id u).const_mul halfEdge))
  have he : (fun x => edgeFiniteValue (halfEdge*x)) = pressureValueScaled := funext edgeFiniteValue_scaled
  rw [he] at h
  exact (eq_div_iff half_pos.ne').mpr (h.unique (scaledDerivative u))

theorem finitePressure_scaled : finitePressure = ∫ u in (0:ℝ)..1,
    -2*pressureValueScaled u-(pressureSlopeScaled u/halfEdge)^2/(2*π) := by
  let G (t : ℝ) := -2*edgeFiniteValue t-(edgeFiniteSlope t)^2/(2*π)
  have he := intervalIntegral.integral_comp_mul_left (a:=(0:ℝ)) (b:=1) G half_pos.ne'
  simp only [mul_zero,mul_one,smul_eq_mul] at he
  have hh : 2/clipRadius=halfEdge⁻¹ := by unfold halfEdge; ring
  rw [finitePressure,hh]
  change _ = _
  rw [← show (∫ u in (0:ℝ)..1,G (halfEdge*u)) = halfEdge⁻¹*(∫ t in (0:ℝ)..halfEdge,G t) from he]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [G,edgeFiniteValue_scaled,edgeFiniteSlope_scaled]

end SphericalLogEnergy.Sector

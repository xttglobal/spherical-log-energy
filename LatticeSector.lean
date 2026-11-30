/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FiniteSector
import ReferenceConstant

noncomputable section
namespace SphericalLogEnergy.Sector
open Triangular Real Finset Polynomial MeasureTheory

def inradius : ℝ := spacing/2
def vertex : ℂ := ⟨inradius,clipRadius/2⟩
def vertexValue := thetaPotential vertex
def coreShift := etaConstant-vertexValue
def singularRadial (r : ℝ) := -log r+π*r^2/2

def referenceEdge (t : ℝ) := thetaPotential ⟨inradius,t⟩-vertexValue
def vertexTrace (r : ℝ) :=
  thetaPotential ((r:ℂ)*Complex.exp (((π/6:ℝ):ℂ)*Complex.I))-vertexValue

/-- The reference edge continued across r = a/2. The trial uses it only up to the vertex. -/
def edgeTrace (r : ℝ) :=
  if inradius ≤ r then referenceEdge (sqrt (r^2-inradius^2))
  else thetaPotential ((inradius-sqrt (inradius^2-r^2):ℝ):ℂ) -
    π*(inradius^2-r^2)-vertexValue

def latticeHarmonic (n : ℕ) : ℝ :=
  (∑' p : ℤ × ℤ,
    (((spacing:ℂ)*((p.1:ℂ)+(p.2:ℂ)*tau))^n)⁻¹).re / n

def harmonics (r u w : ℝ) := ∑' k : ℕ,
  latticeHarmonic (6*(k+1))*r^(6*(k+1))*
    ((-1:ℝ)^(k+1)+(6*w/π)^2*(cos ((k+1:ℕ)*π*u)-(-1:ℝ)^(k+1)))

def sectorLength (d θ : ℝ) := d/cos θ

private theorem radius_relations :
    inradius^2 = 3*clipRadius^2/4 ∧ 0 < inradius ∧ 0 < clipRadius := by
  have hR : 0 < clipRadius := by unfold clipRadius radiusSq; positivity
  have hd : 0 < inradius := by unfold inradius spacing; positivity
  refine ⟨?_,hd,hR⟩
  rw [inradius,spacing,div_pow,Real.sq_sqrt (by positivity),clipRadius_sq,radiusSq]
  ring

theorem vertex_polar : (clipRadius:ℂ)*Complex.exp (((π/6:ℝ):ℂ)*Complex.I) = vertex := by
  obtain ⟨hs,hd,hR⟩ := radius_relations
  have h : clipRadius*(sqrt 3/2) = inradius := by
    have h₀ : (clipRadius*(sqrt 3/2))^2 = inradius^2 := by
      rw [mul_pow,div_pow,Real.sq_sqrt (by norm_num),hs]; ring
    nlinarith [mul_pos hR (by positivity : 0 < sqrt 3/2)]
  rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,cos_pi_div_six,sin_pi_div_six]
  apply Complex.ext <;> simp [vertex,Complex.mul_re,Complex.mul_im,h] <;> ring

@[simp] theorem vertexTrace_clip : vertexTrace clipRadius = 0 := by
  rw [vertexTrace,vertex_polar,vertexValue,sub_self]

@[simp] theorem edgeTrace_clip : edgeTrace clipRadius = 0 := by
  obtain ⟨hs,hd,hR⟩ := radius_relations
  have hdR : inradius ≤ clipRadius := by nlinarith [sq_nonneg clipRadius]
  have h : sqrt (clipRadius^2-inradius^2) = clipRadius/2 := by
    apply (sqrt_eq_iff_eq_sq (by nlinarith [sq_nonneg clipRadius]) (by positivity)).mpr
    nlinarith
  simp [edgeTrace,hdR,h,referenceEdge,vertexValue,vertex]

def trialRegular (d m w r θ : ℝ) :=
  let L := sectorLength d θ
  let u := (θ-m)/w
  coreShift+harmonics r u w+(r/L)^2*(edgeTrace L-singularRadial L-coreShift-harmonics L u w)

def trial (d m w r θ : ℝ) := singularRadial r+trialRegular d m w r θ

theorem trial_on_facet {d m w θ : ℝ} (hL : sectorLength d θ ≠ 0) :
    trial d m w (sectorLength d θ) θ = edgeTrace (sectorLength d θ) := by
  simp [trial,trialRegular,div_self hL]
  <;> ring

theorem angular_harmonic_on_rays (r w : ℝ) {u : ℝ} (hu : u = 1 ∨ u = -1) :
    harmonics r u w = ∑' k : ℕ, latticeHarmonic (6*(k+1))*r^(6*(k+1))*(-1)^(k+1) := by
  apply tsum_congr
  intro k
  have h : cos (((k:ℝ)+1)*π) = (-1:ℝ)^(k+1) := by simpa using Real.cos_nat_mul_pi (k+1)
  rcases hu with rfl | rfl <;> simp [h]

def sectorDirichlet (d m w θ : ℝ) :=
  ∫ r in (0:ℝ)..sectorLength d θ,
    ((deriv (fun s => trialRegular d m w s θ) r)^2+
     (deriv (fun t => trialRegular d m w r t) θ)^2/r^2)*r

def straightAction (d m w : ℝ) := ∫ θ in (m-w)..(m+w),
  let L := sectorLength d θ
  π*L^4/8-L^2/2+log L/(2*π)-edgeTrace L*(L^2-1/π)-sectorDirichlet d m w θ/(2*π)

def flatArea (d m w : ℝ) := d^2*(tan (m+w)-tan (m-w))/2

def edgePressure := (2/clipRadius)*(∫ t in (0:ℝ)..(clipRadius/2),
  -2*referenceEdge t-(deriv referenceEdge t)^2/(2*π))
def diskAction := log clipRadius-π*clipRadius^2+π^2*clipRadius^4/4
def circularLoss := ∫ r in (0:ℝ)..clipRadius, (deriv vertexTrace r+1/r-π*r)^2*r
def angleCoefficient := (diskAction-circularLoss)/(2*π)-edgePressure*clipRadius^2/2
def facetCoefficient := (etaConstant-diskAction+circularLoss+edgePressure*(π*clipRadius^2-1))/6

theorem reference_calibration : edgePressure+2*π*angleCoefficient+6*facetCoefficient = etaConstant := by
  unfold angleCoefficient facetCoefficient
  field_simp [Real.pi_ne_zero]
  <;> ring

theorem circular_action (t : ℝ) :
    t*(diskAction-circularLoss)/(2*π) = edgePressure*(t*clipRadius^2/2)+angleCoefficient*t := by
  unfold angleCoefficient
  ring

def exactMargin (d m w : ℝ) :=
  straightAction d m w-edgePressure*flatArea d m w-2*angleCoefficient*w-facetCoefficient

theorem exactMargin_zero_width (d m : ℝ) : exactMargin d m 0 = -facetCoefficient := by
  simp [exactMargin,straightAction,flatArea]

def edgeCosineCoeff (j : ℕ) : ℝ := (π/spacing)^(2*j)/(2*j).factorial

def cosinePolynomial : ℝ[X] := ∑ j ∈ range 13, C (edgeCosineCoeff j)*X^j

def thetaPolynomial : ℝ[X] := ∏ j ∈ range 8,
  let t := nome^(j+1)
  C ((1-t)^2)+C (4*t)*X

/-- The finite evaluator attached to the specific unit-density triangular lattice. -/
def latticeModel : FiniteModel :=
  ⟨cosinePolynomial,thetaPolynomial,inradius^2,
   fun k => latticeHarmonic (harmonicOrder k),coreShift,edgePressure,angleCoefficient,facetCoefficient⟩

theorem latticeModel_cosine (s : ℝ) : latticeModel.cosine s =
    ∑ j ∈ range 13, edgeCosineCoeff j*(s-inradius^2)^j := by
  simp [FiniteModel.cosine,latticeModel,cosinePolynomial,Polynomial.eval_finsetSum]

theorem latticeModel_theta (c : ℝ) : latticeModel.thetaFactors.eval (c^2) =
    ∏ j ∈ range 8, ((1-nome^(j+1))^2+4*nome^(j+1)*c^2) := by
  simp [latticeModel,thetaPolynomial,Polynomial.eval_prod]

end SphericalLogEnergy.Sector

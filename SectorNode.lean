/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FiniteTranslation

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Finset Polynomial

theorem cosinePolynomial_coeff (j : ℕ) : cosinePolynomial.coeff j =
    if j < 13 then edgeCosineCoeff j else 0 := by
  simp [cosinePolynomial,finsetSum_coeff,coeff_C_mul_X_pow]

theorem cosinePolynomial_degree : cosinePolynomial.natDegree ≤ 12 := by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  exact (natDegree_C_mul_X_pow_le _ _).trans (by simpa [Nat.lt_succ_iff] using hk)

theorem thetaPolynomial_degree : thetaPolynomial.natDegree ≤ 8 := by
  let F (j : ℕ) : ℝ[X] := C ((1-Triangular.nome^(j+1))^2)+C (4*Triangular.nome^(j+1))*X
  change (∏ j ∈ range 8,F j).natDegree ≤ 8
  apply (natDegree_prod_le ..).trans
  calc
    _ ≤ ∑ _j ∈ range 8, 1 := by
      apply sum_le_sum
      intro j _
      dsimp only [F]
      apply (natDegree_add_le ..).trans
      apply max_le (by rw [natDegree_C]; decide)
      simpa using natDegree_C_mul_X_pow_le (4*Triangular.nome^(j+1)) 1
    _ = _ := by simp

structure NodeParameters where
  piValue : ℝ
  distanceSq : ℝ
  radiusSq : ℝ
  cc : ℕ → ℝ
  sc : ℕ → ℝ
  harmonic : Fin 12 → ℝ
  shift : ℝ
  alpha : ℝ
  beta : ℝ

structure QuadratureSample where
  x : ℝ
  weight : ℝ
  cosines : Fin 12 → ℝ
  sines : Fin 12 → ℝ

def differentiatedHorner (c : ℕ → ℝ) (x : ℝ) (n : ℕ) :=
  horner (fun k => (k+1:ℕ)*c (k+1)) x 0 n

def NodeParameters.product (c : NodeParameters) (s : ℝ) :=
  let cv := horner c.cc (s-c.distanceSq) 0 12
  cv * horner c.sc (cv^2) 0 8

def NodeParameters.trace (c : NodeParameters) (s : ℝ) :=
  -log (c.product s/c.product c.radiusSq) + c.piValue*(s-c.radiusSq)

def NodeParameters.slope (c : NodeParameters) (s : ℝ) :=
  let cv := horner c.cc (s-c.distanceSq) 0 12
  let cs := differentiatedHorner c.cc (s-c.distanceSq) 11
  let sv := horner c.sc (cv^2) 0 8
  let ss := differentiatedHorner c.sc (cv^2) 7
  c.piValue-cs*(1/cv+2*cv*ss/sv)

def NodeParameters.modes (c : NodeParameters) (u : QuadratureSample) (d m w : ℝ) : Modes :=
  let theta := m+w*u.x
  let s := (d/cos theta)^2
  let amp := 6*w/c.piValue
  let rn (k : Fin 12) := (s^3)^(k.val+1)*c.harmonic k
  let sign (k : Fin 12) := (-1:ℝ)^(k.val+1)
  let D (k : Fin 12) := rn k*(sign k+amp^2*(u.cosines k-sign k))
  let E (k : Fin 12) := -amp*harmonicOrder k*rn k*u.sines k
  let q := -log s/2+c.piValue*s/2
  let d0 := c.trace s-q-c.shift-∑ k,D k
  let e0 := (2*s*c.slope s+1-c.piValue*s-(∑ k,(harmonicOrder k:ℝ)*D k)-2*d0)*
    (sin theta/cos theta) + amp*∑ k,(harmonicOrder k:ℝ)*rn k*u.sines k
  ⟨Fin.cases d0 D,Fin.cases e0 E⟩

def NodeParameters.weighted (c : NodeParameters) (u : QuadratureSample) (d m w : ℝ) : ℝ :=
  let s := (d/cos (m+w*u.x))^2
  let logRadius := log s/2
  let M := c.modes u d m w
  let energy := ∑ i, ∑ j with j ≤ i, (if i = j then 1 else 2)*
    ((modeOrder i:ℝ)*modeOrder j*M.radial i*M.radial j+M.angular i*M.angular j) /
    ((modeOrder i:ℝ)+modeOrder j)
  u.weight*(c.piValue*s^2/8-s/2+logRadius/(2*c.piValue)-c.trace s*(s-1/c.piValue)-
    energy/(2*c.piValue)-c.alpha*s/2-c.beta)

def physicalParameters : NodeParameters :=
  ⟨π,inradius^2,radiusSq,cosinePolynomial.coeff,thetaPolynomial.coeff,
    latticeModel.harmonic,coreShift,edgePressure,angleCoefficient⟩

def physicalSample (i : Fin 96) : QuadratureSample :=
  ⟨Gauss.node i,Gauss.weight i,fun k => cos ((k.val+1:ℕ)*(π*Gauss.node i)),
    fun k => sin ((k.val+1:ℕ)*(π*Gauss.node i))⟩

theorem physical_product (s : ℝ) : physicalParameters.product s = latticeModel.traceProduct s := by
  simp only [NodeParameters.product,physicalParameters,horner_eval _ _ cosinePolynomial_degree,
    horner_eval _ _ thetaPolynomial_degree,FiniteModel.traceProduct,FiniteModel.cosine,latticeModel]

theorem physical_trace (s : ℝ) : physicalParameters.trace s = latticeModel.edgeTrace s := by
  change -log (physicalParameters.product s/physicalParameters.product radiusSq)+π*(s-radiusSq) = _
  rw [physical_product,physical_product]
  rfl

theorem physical_slope (s : ℝ) : physicalParameters.slope s = latticeModel.edgeTraceSlope s := by
  simp only [NodeParameters.slope,physicalParameters,horner_eval _ _ cosinePolynomial_degree,
    horner_eval _ _ thetaPolynomial_degree,differentiatedHorner,
    horner_derivative_eval _ _ (n:=11) cosinePolynomial_degree,
    horner_derivative_eval _ _ (n:=7) thetaPolynomial_degree,FiniteModel.edgeTraceSlope,
    FiniteModel.cosine,latticeModel,one_div]

theorem physical_modes (i : Fin 96) (d m w : ℝ) :
    physicalParameters.modes (physicalSample i) d m w = latticeModel.modes d m w (Gauss.node i) := by
  have hr (s : ℝ) (k : Fin 12) : (s^3)^(k.val+1)*latticeHarmonic (harmonicOrder k) =
      latticeHarmonic (harmonicOrder k)*s^(3*(k.val+1)) := by rw [← pow_mul,mul_comm]
  have hphase (t u : ℝ) : t*(π*u) = t*π*u := (mul_assoc ..).symm
  simp only [NodeParameters.modes,FiniteModel.modes,physicalSample,physical_trace,physical_slope]
  simp only [physicalParameters,latticeModel,hr,hphase,Real.tan_eq_sin_div_cos]

theorem physical_weighted_node (i : Fin 96) (d m w : ℝ) :
    physicalParameters.weighted (physicalSample i) d m w =
      Gauss.weight i*latticeModel.integrand d m w (Gauss.node i) := by
  simp only [NodeParameters.weighted,physical_modes,FiniteModel.integrand,Modes.dirichlet_lower_triangle,
    physical_trace]
  simp only [physicalParameters,physicalSample,latticeModel,one_div]
  ring

end SphericalLogEnergy.Sector

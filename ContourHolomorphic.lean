/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ContourEnvelope
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

noncomputable section
namespace SphericalLogEnergy.Sector
open Finset

private theorem finite_cosine_diff : Differentiable ℂ finiteCosineC := by
  unfold finiteCosineC
  fun_prop

private theorem finite_cosine_deriv_diff : Differentiable ℂ finiteCosineDerivC := by
  unfold finiteCosineDerivC
  fun_prop

private theorem finite_theta_diff : Differentiable ℂ finiteThetaC := by
  unfold finiteThetaC
  fun_prop

private theorem finite_theta_deriv_diff : Differentiable ℂ finiteThetaDerivC := by
  unfold finiteThetaDerivC
  fun_prop

theorem contour_differentiableAt {d m w u : ℂ → ℂ} {z : ℂ}
    (hd : DifferentiableAt ℂ d z) (hm : DifferentiableAt ℂ m z)
    (hw : DifferentiableAt ℂ w z) (hu : DifferentiableAt ℂ u z)
    (H : ContourDomain (d z) (m z) (w z) (u z)) :
    DifferentiableAt ℂ (fun t => contourIntegrand (d t) (m t) (w t) (u t)) z := by
  let θ (t : ℂ) := m t+w t*u t
  let s (t : ℂ) := (d t/Complex.cos (θ t))^2
  let ell (t : ℂ) := analyticLogRadius (d t) (θ t)
  let A (t : ℂ) := 6*w t/(Real.pi:ℂ)
  let p (t : ℂ) := finiteCosineC (s t)
  let q (t : ℂ) := finiteThetaC ((p t)^2)
  have hθ : DifferentiableAt ℂ θ z := hm.add (hw.mul hu)
  have hcos : DifferentiableAt ℂ (fun t => Complex.cos (θ t)) z := Complex.differentiableAt_cos.comp z hθ
  have hpos (v : ℂ) (hv : 0<v.re) : v≠0 := fun he => by simp [he] at hv
  have hcn : Complex.cos (θ z) ≠ 0 := hpos _ H.cosine
  have hs : DifferentiableAt ℂ s z := (hd.div hcos hcn).pow 2
  have hA : DifferentiableAt ℂ A z := by dsimp [A]; fun_prop
  have hell : DifferentiableAt ℂ ell z := by
    apply DifferentiableAt.const_mul
    exact (hd.clog (Complex.mem_slitPlane_iff.mpr (Or.inl H.distance))).sub
      (hcos.clog (Complex.mem_slitPlane_iff.mpr (Or.inl H.cosine)))
  have hp : DifferentiableAt ℂ p z := (finite_cosine_diff _).comp z hs
  have hq : DifferentiableAt ℂ q z := (finite_theta_diff _).comp z (hp.pow 2)
  have hl := H.lower
  have hsn : s z ≠ 0 := norm_pos_iff.mp (by change 0<‖s z‖; change 0.036≤‖s z‖ at hl; linarith)
  have hquot := (cosine_quotient_bound H.lower H.upper).1
  obtain ⟨hc,_,ht,_⟩ := cosine_theta_band H.lower H.upper
  change 0.036 ≤ ‖p z‖ at hc
  change 0.9 ≤ (q z).re at ht
  have hpn : p z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hqn : q z ≠ 0 := hpos _ (by linarith)
  change 1≤(p z/s z).re at hquot
  have hprim : DifferentiableAt ℂ (fun t => finiteTracePrimitive (s t) (ell t)) z := by
    exact (hell.add ((hp.div hs hsn).clog (Complex.mem_slitPlane_iff.mpr (Or.inl (show 0<(p z/s z).re from lt_of_lt_of_le zero_lt_one hquot))))).add
      (hq.clog (Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith only [ht]))))
  have hF : DifferentiableAt ℂ (fun t => finiteTraceC (s t) (ell t)) z := by
    unfold finiteTraceC
    fun_prop
  have hFs : DifferentiableAt ℂ (fun t => finiteTraceSlopeC (s t)) z := by
    have hcp := (finite_cosine_deriv_diff _).comp z hs
    have htp := (finite_theta_deriv_diff _).comp z (hp.pow 2)
    change DifferentiableAt ℂ (fun t => (Real.pi:ℂ)-finiteCosineDerivC (s t)*
      ((p t)⁻¹+2*p t*finiteThetaDerivC ((p t)^2)/q t)) z
    exact (differentiableAt_const (c:=(Real.pi:ℂ))).sub (hcp.mul ((hp.inv hpn).add
      (((hp.const_mul 2).mul htp).div hq hqn)))
  have hD (k : Fin 12) : DifferentiableAt ℂ (fun t => modeDC (s t) (A t) (u t) k) z := by
    unfold modeDC nodeRadialC nodePhaseC
    fun_prop
  have hE (k : Fin 12) : DifferentiableAt ℂ (fun t => modeEC (s t) (A t) (u t) k) z := by
    unfold modeEC nodeRadialC nodePhaseC
    fun_prop
  have hδ : DifferentiableAt ℂ (fun t => contourDelta (s t) (ell t) (A t) (u t)) z := by
    unfold contourDelta
    fun_prop
  have hT : DifferentiableAt ℂ (fun t => Complex.tan (θ t)) z :=
    (Complex.differentiableAt_sin.comp z hθ).div hcos hcn
  have hB : DifferentiableAt ℂ (fun t => contourAngularDelta (s t) (ell t) (A t) (u t) (Complex.tan (θ t))) z := by
    unfold contourAngularDelta
    fun_prop
  let D (t : ℂ) : Fin 13 → ℂ := Fin.cases (contourDelta (s t) (ell t) (A t) (u t)) (modeDC (s t) (A t) (u t))
  let E (t : ℂ) : Fin 13 → ℂ := Fin.cases (contourAngularDelta (s t) (ell t) (A t) (u t) (Complex.tan (θ t))) (modeEC (s t) (A t) (u t))
  have hDD (i : Fin 13) : DifferentiableAt ℂ (fun t => D t i) z :=
    Fin.cases hδ hD i
  have hEE (i : Fin 13) : DifferentiableAt ℂ (fun t => E t i) z :=
    Fin.cases hB hE i
  have hsum : DifferentiableAt ℂ (fun t => complexDirichlet (D t) (E t)) z := by
    unfold complexDirichlet
    fun_prop
  change DifferentiableAt ℂ (fun t => (Real.pi:ℂ)*(s t)^2/8-s t/2+ell t/(4*(Real.pi:ℂ))-
    finiteTraceC (s t) (ell t)*(s t-(Real.pi:ℂ)⁻¹)-complexDirichlet (D t) (E t)/(2*(Real.pi:ℂ))-
    (edgePressure:ℂ)*s t/2-(angleCoefficient:ℂ)) z
  fun_prop

end SphericalLogEnergy.Sector

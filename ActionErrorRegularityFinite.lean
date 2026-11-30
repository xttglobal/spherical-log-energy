/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ContourEnvelope
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

noncomputable section
namespace SphericalLogEnergy.Sector.ActionError
open Set Real MeasureTheory

def length (d m w u : ℂ) := d/Complex.cos (m+w*u)
def scale (w : ℂ) := 6*w/(π:ℂ)
def rad (s ell A u x : ℂ) := 2*contourDelta s ell A u*x+
  ∑ k,(harmonicOrder k:ℂ)*modeDC s A u k*x^(harmonicOrder k-1)
def ang (s ell A T u x : ℂ) := contourAngularDelta s ell A u T*x+
  ∑ k,modeEC s A u k*x^(harmonicOrder k-1)

theorem segment_domain {d₀ m₀ w₀ u : ℝ} {d m w : ℂ} (H : ComplexParameters d₀ m₀ w₀ d m w)
    (hu : u∈Icc (-1:ℝ) 1) :
    ContourDomain d m w (u:ℂ) ∧ ‖analyticLogRadius d (m+w*(u:ℂ))‖≤26 ∧
    ‖scale w‖≤2.2 ∧ ‖Complex.tan (m+w*(u:ℂ))‖≤4 := by
  obtain ⟨z,hn,he⟩ := unit_segment_image hu
  simpa only [he,scale] using ellipse_domain H (z:=z) (by rw [hn]) (by rw [hn]; norm_num)

private theorem finite_trace_reg {s e : ℂ} (hl : 0.036≤‖s‖) (hu : ‖s‖≤0.49) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ => finiteTraceC p.1 p.2) (s,e) ∧
    DifferentiableAt ℂ finiteTraceSlopeC s := by
  have hc : Differentiable ℂ finiteCosineC := by unfold finiteCosineC; fun_prop
  have hc' : Differentiable ℂ finiteCosineDerivC := by unfold finiteCosineDerivC; fun_prop
  have ht : Differentiable ℂ finiteThetaC := by unfold finiteThetaC; fun_prop
  have ht' : Differentiable ℂ finiteThetaDerivC := by unfold finiteThetaDerivC; fun_prop
  obtain ⟨hcn,_,htp,_⟩ := cosine_theta_band hl hu
  have he := (cosine_quotient_bound hl hu).1
  have cn := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hcn)
  have sn := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hl)
  have tn : finiteThetaC ((finiteCosineC s)^2) ≠ 0 := by intro h; rw [h] at htp; norm_num at htp
  have a : finiteCosineC s/s∈Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))
  have b : finiteThetaC ((finiteCosineC s)^2)∈Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))
  have cp : DifferentiableAt ℂ (fun p : ℂ × ℂ => finiteCosineC p.1) (s,e) :=
    (hc s).comp (f:=fun p : ℂ × ℂ => p.1) (s,e) differentiableAt_fst
  have tp := (ht ((finiteCosineC s)^2)).comp (s,e) (cp.pow 2)
  have cq : DifferentiableAt ℂ (fun p : ℂ × ℂ => finiteCosineC p.1/p.1) (s,e) := by
    simp only [div_eq_mul_inv]; exact cp.mul (differentiableAt_fst.inv sn)
  have prim : DifferentiableAt ℂ (fun p : ℂ × ℂ => finiteTracePrimitive p.1 p.2) (s,e) :=
    (differentiableAt_snd.add (cq.clog a)).add (tp.clog b)
  constructor
  · unfold finiteTraceC
    exact ((prim.sub_const _).neg).add ((differentiableAt_fst.sub_const _).const_mul _)
  · unfold finiteTraceSlopeC
    exact (differentiableAt_const (c:=(π:ℂ))).sub ((hc' s).mul (((hc s).inv cn).add ((((hc s).const_mul 2).mul
      ((ht' _).comp s ((hc s).pow 2))).div ((ht _).comp s ((hc s).pow 2)) tn)))

abbrev Args := ℂ × ℂ × ℂ × ℂ × ℂ
def radAt (p : Args) := rad ((length p.1 p.2.1 p.2.2.1 p.2.2.2.1)^2)
  (analyticLogRadius p.1 (p.2.1+p.2.2.1*p.2.2.2.1)) (scale p.2.2.1) p.2.2.2.1 p.2.2.2.2
def angAt (p : Args) := ang ((length p.1 p.2.1 p.2.2.1 p.2.2.2.1)^2)
  (analyticLogRadius p.1 (p.2.1+p.2.2.1*p.2.2.2.1)) (scale p.2.2.1)
  (Complex.tan (p.2.1+p.2.2.1*p.2.2.2.1)) p.2.2.2.1 p.2.2.2.2

theorem finite_reg (p : Args) (H : ContourDomain p.1 p.2.1 p.2.2.1 p.2.2.2.1) :
    DifferentiableAt ℂ radAt p ∧ DifferentiableAt ℂ angAt p := by
  let θ := fun q : Args => q.2.1+q.2.2.1*q.2.2.2.1
  let s := fun q : Args => (length q.1 q.2.1 q.2.2.1 q.2.2.2.1)^2
  let e := fun q : Args => analyticLogRadius q.1 (θ q)
  let A := fun q : Args => scale q.2.2.1
  let u := fun q : Args => q.2.2.2.1
  let x := fun q : Args => q.2.2.2.2
  have hθ : DifferentiableAt ℂ θ p := by unfold θ; fun_prop
  have hcos := Complex.differentiableAt_cos.comp p hθ
  have nz : Complex.cos (θ p)≠0 := by intro h; have t := H.cosine; change 0<(Complex.cos (θ p)).re at t; rw [h] at t; norm_num at t
  have hfst : DifferentiableAt ℂ (fun q : Args => q.1) p := differentiableAt_fst
  have hs : DifferentiableAt ℂ s p := by
    change DifferentiableAt ℂ (fun q : Args => (q.1/Complex.cos (θ q))^2) p
    simp only [div_eq_mul_inv]; exact (hfst.mul (hcos.inv nz)).pow 2
  have hE : DifferentiableAt ℂ e p := ((hfst.clog (Complex.mem_slitPlane_iff.mpr (Or.inl H.distance))).sub
    (hcos.clog (Complex.mem_slitPlane_iff.mpr (Or.inl H.cosine)))).const_mul 2
  have hT : DifferentiableAt ℂ (fun q => Complex.tan (θ q)) p := by
    simp only [Complex.tan,div_eq_mul_inv]; exact (Complex.differentiableAt_sin.comp p hθ).mul (hcos.inv nz)
  obtain ⟨hf₀,hsl₀⟩ := finite_trace_reg (e:=e p) H.lower H.upper
  have hf : DifferentiableAt ℂ (fun q => finiteTraceC (s q) (e q)) p := hf₀.comp (f:=fun q => (s q,e q)) p (hs.prodMk hE)
  have hsl : DifferentiableAt ℂ (fun q => finiteTraceSlopeC (s q)) p := hsl₀.comp (g:=finiteTraceSlopeC) (f:=s) p hs
  have hA : DifferentiableAt ℂ A p := by unfold A scale; fun_prop
  have hu : DifferentiableAt ℂ u p := by unfold u; fun_prop
  have hx : DifferentiableAt ℂ x p := by unfold x; fun_prop
  have hd (i : Fin 12) : DifferentiableAt ℂ (fun q => modeDC (s q) (A q) (u q) i) p := by
    unfold modeDC nodeRadialC nodePhaseC; fun_prop
  have hy (i : Fin 12) : DifferentiableAt ℂ (fun q => modeEC (s q) (A q) (u q) i) p := by
    unfold modeEC nodeRadialC nodePhaseC; fun_prop
  have hΔ : DifferentiableAt ℂ (fun q => contourDelta (s q) (e q) (A q) (u q)) p := by unfold contourDelta; fun_prop
  have hβ : DifferentiableAt ℂ (fun q => contourAngularDelta (s q) (e q) (A q) (u q) (Complex.tan (θ q))) p := by
    unfold contourAngularDelta; fun_prop
  constructor
  · change DifferentiableAt ℂ (fun q => rad (s q) (e q) (A q) (u q) (x q)) p
    unfold rad; fun_prop
  · change DifferentiableAt ℂ (fun q => ang (s q) (e q) (A q) (Complex.tan (θ q)) (u q) (x q)) p
    unfold ang; fun_prop

end SphericalLogEnergy.Sector.ActionError

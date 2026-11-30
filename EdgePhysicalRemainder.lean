/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EdgeErrorDerivative
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section
namespace SphericalLogEnergy.Sector
open Triangular Real Set Metric Filter
open scoped Topology

private theorem real_edge_bands {s : ℝ} (hl : 0.036≤s) (hu : s≤0.49)
    (hx : |s-inradius^2|≤0.23) :
    0.036≤‖(s:ℂ)‖ ∧ ‖(s:ℂ)‖≤0.49 ∧ ‖(s:ℂ)-((inradius^2:ℝ):ℂ)‖≤0.23 := by
  simp only [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤s)]
  exact ⟨hl,hu,hx⟩

theorem edge_reference_radius_band : 0.036≤radiusSq ∧ radiusSq≤0.49 ∧ |radiusSq-inradius^2|≤0.23 := by
  have hr := radiusSq_bounds
  have hi := geometric_constants_enclosed.2.1
  norm_num [Archive.Endpoints.contains,Archive.d2Bounds] at hi
  exact ⟨by linarith [hr.1],by linarith [hr.2],abs_le.mpr ⟨by linarith [hr.1,hi.2],by linarith [hr.2,hi.1]⟩⟩

private theorem prefactor_ne_zero : edgePrefactor≠0 :=
  mul_ne_zero (by norm_num) (pow_ne_zero _ (Function.Periodic.qParam_ne_zero _))

private theorem edge_factor_ne {s : ℝ} (hl : 0.036≤s) (hu : s≤0.49) :
    latticeModel.cosine s≠0 ∧ latticeModel.thetaFactors.eval ((latticeModel.cosine s)^2)≠0 := by
  have hn : ‖(s:ℂ)‖=s := by simp [abs_of_pos (by linarith : 0<s)]
  obtain ⟨hc,_,ht,_⟩ := cosine_theta_band (s:=(s:ℂ)) (by rwa [hn]) (by rwa [hn])
  rw [complex_cosine_real] at hc ht
  rw [←Complex.ofReal_pow,finiteThetaC_real,Complex.ofReal_re] at ht
  exact ⟨fun he => by norm_num [he] at hc,ne_of_gt (by change 0<thetaPolynomial.eval _; linarith only [ht])⟩

private theorem physical_log_product {s : ℝ} (hl : 0.036≤s) (hu : s≤0.49) (hx : |s-inradius^2|≤0.23) :
    log ‖edgePrefactor*edgeProduct s‖ = log ‖edgePrefactor‖+
      log (latticeModel.traceProduct s)+(edgeLogError s).re := by
  obtain ⟨h1,h2,h3⟩ := real_edge_bands hl hu hx
  have he := edgeProduct_error_exp h1 h2 h3
  have heq : trueCosineC (s:ℂ) = edgeCosine s := by
    unfold trueCosineC edgeCosine
    push_cast
    rfl
  dsimp only at he
  rw [complex_cosine_real,theta_truncated_real,←Complex.ofReal_mul,heq] at he
  change (latticeModel.traceProduct s:ℂ)*Complex.exp (edgeLogError (s:ℂ))=edgeProduct s at he
  have hf := edge_factor_ne hl hu
  have hn : latticeModel.traceProduct s ≠ 0 := mul_ne_zero hf.1 hf.2
  rw [←he,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp,
    log_mul (norm_ne_zero_iff.mpr prefactor_ne_zero) (mul_ne_zero (abs_ne_zero.mpr hn) (exp_ne_zero _)),
    log_mul (abs_ne_zero.mpr hn) (exp_ne_zero _),log_abs,log_exp]
  ring

theorem physical_edge_error_identity {r : ℝ} (hr : 0≤r) (hl : 0.036≤r^2) (hu : r^2≤0.49)
    (hx : |r^2-inradius^2|≤0.23) :
    edgeTrace r = latticeModel.edgeTrace (r^2)+(edgeLogError radiusSq).re-(edgeLogError (r^2:ℝ)).re := by
  obtain ⟨h1,h2,h3⟩ := edge_reference_radius_band
  have hR := edgeTrace_product (r:=clipRadius) (by linarith [radius_enclosure.1])
  rw [edgeTrace_clip,clipRadius_sq,physical_log_product h1 h2 h3] at hR
  have f := edge_factor_ne hl hu
  have g := edge_factor_ne h1 h2
  have hf : latticeModel.traceProduct (r^2) ≠ 0 := mul_ne_zero f.1 f.2
  have hg : latticeModel.traceProduct radiusSq ≠ 0 := mul_ne_zero g.1 g.2
  rw [edgeTrace_product hr,physical_log_product hl hu hx,FiniteModel.edgeTrace,log_div hf hg]
  linarith

theorem physical_edge_error {r : ℝ} (hr : 0≤r) (hl : 0.036≤r^2) (hu : r^2≤0.49)
    (hx : |r^2-inradius^2|≤0.23) :
    |edgeTrace r-latticeModel.edgeTrace (r^2)| ≤ 46/10^21 := by
  obtain ⟨h1,h2,h3⟩ := edge_reference_radius_band
  obtain ⟨a,b,c⟩ := real_edge_bands h1 h2 h3
  obtain ⟨u,v,w⟩ := real_edge_bands hl hu hx
  have H := (Complex.abs_re_le_norm _).trans (edgeLogError_bound a b c)
  have K := (Complex.abs_re_le_norm _).trans (edgeLogError_bound u v w)
  rw [physical_edge_error_identity hr hl hu hx]
  rw [show latticeModel.edgeTrace (r^2)+(edgeLogError ↑radiusSq).re-(edgeLogError (r^2:ℝ)).re-latticeModel.edgeTrace (r^2)=
           (edgeLogError ↑radiusSq).re-(edgeLogError (r^2:ℝ)).re by ring]
  simpa only [abs_neg,sub_eq_add_neg] using (abs_sub _ _).trans (by linarith only [H,K])

theorem physical_edge_derivative {r : ℝ} (hr : 0<r) (hl : 0.036<r^2) (hu : r^2<0.49)
    (hx : |r^2-inradius^2|<0.23) :
    deriv edgeTrace r=2*r*(latticeModel.edgeTraceSlope (r^2)-(deriv edgeLogError (r^2:ℝ)).re) := by
  have f := edge_factor_ne hl.le hu.le
  have g := edge_factor_ne edge_reference_radius_band.1 edge_reference_radius_band.2.1
  have hfin := latticeModel.hasDerivAt_edgeTrace f.1 f.2 (mul_ne_zero g.1 g.2)
  obtain ⟨h1,h2,h3⟩ := real_edge_bands hl.le hu.le hx.le
  have hreal := (edgeLogError_diff h1 h2 h3).hasDerivAt.real_of_complex
  have hpow : HasDerivAt (fun t : ℝ => t^2) (2*r) r := by simpa using hasDerivAt_pow 2 r
  have h := ((hfin.comp (h:=fun t : ℝ => t^2) r hpow).add_const (edgeLogError radiusSq).re).sub
    (hreal.comp (h:=fun t : ℝ => t^2) r hpow)
  have he : edgeTrace =ᶠ[𝓝 r] (fun t : ℝ =>
      latticeModel.edgeTrace (t^2)+(edgeLogError radiusSq).re-(edgeLogError (t^2:ℝ)).re) := by
    have hc : Continuous (fun t : ℝ => t^2) := by fun_prop
    have ha : Continuous (fun t : ℝ => |t^2-inradius^2|) := by fun_prop
    filter_upwards [lt_mem_nhds hr,hc.continuousAt (lt_mem_nhds hl),hc.continuousAt (gt_mem_nhds hu),
      ha.continuousAt (gt_mem_nhds hx)] with t ht hl' hu' hx'
    exact physical_edge_error_identity ht.le hl'.le hu'.le hx'.le
  have hactual : HasDerivAt edgeTrace _ r := h.congr_of_eventuallyEq he
  exact hactual.deriv.trans (by ring)

end SphericalLogEnergy.Sector

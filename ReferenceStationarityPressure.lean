/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReferenceStationarityFlux
import ReferenceStationarityRectangle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

noncomputable section
namespace SphericalLogEnergy.Sector.Stationarity
open Real Triangular Set Filter Topology MeasureTheory
open scoped ComplexConjugate

def edgeLoad (y : ℝ) := -2*referenceEdge y-(deriv referenceEdge y)^2/(2*π)

theorem field_conj (z : ℂ) : harmonicField (conj z) = conj (harmonicField z) := by
  rw [harmonicField,harmonicField,Complex.conj_tsum]
  apply tsum_congr
  intro k; simp [complexHarmonicTerm]

theorem edge_conj (y : ℝ) : cartPoint inradius (-y) = conj (cartPoint inradius y) := by
  rw [cart_mk,cart_mk]; apply Complex.ext <;> simp

private theorem edge_nonzero (y : ℝ) : cartPoint inradius y ≠ 0 := by
  have h : 0 < inradius := by unfold inradius spacing; positivity
  intro z; exact h.ne' (by simpa [cart_mk] using congrArg Complex.re z)

private theorem edge_small {y : ℝ} (hy : y∈Icc (-halfEdge) halfEdge) : ‖cartPoint inradius y‖ < spacing := by
  rw [cart_mk]; exact (edgeCoordinate_norm_le (abs_le.mpr hy)).trans_lt clip_below_spacing

theorem edge_even {y : ℝ} (h : ‖cartPoint inradius y‖ < spacing) : referenceEdge (-y)=referenceEdge y := by
  change thetaPotential (⟨inradius,-y⟩:ℂ)-vertexValue=thetaPotential (⟨inradius,y⟩:ℂ)-vertexValue
  rw [←cart_mk,←cart_mk,edge_conj]
  have h' : ‖conj (cartPoint inradius y)‖ < spacing := by simpa using h
  have nz : conj (cartPoint inradius y) ≠ 0 := by simpa using edge_nonzero y
  rw [stationarity_potential_series h' nz,stationarity_potential_series h (edge_nonzero y),field_conj]
  simp

theorem edgeLoad_even {y : ℝ} (hy : y∈Icc (-halfEdge) halfEdge) : edgeLoad (-y) = edgeLoad y := by
  have c : Continuous (fun x => ‖cartPoint inradius x‖) := by unfold cartPoint; fun_prop
  have eq : (fun x => referenceEdge (-x)) =ᶠ[𝓝 y] referenceEdge := by
    filter_upwards [c.continuousAt.eventually_lt continuousAt_const (edge_small hy)] with x hx
    exact edge_even hx
  have dd := eq.deriv_eq
  rw [deriv_comp_neg] at dd
  unfold edgeLoad; rw [edge_even (edge_small hy), ←dd]; ring

theorem edgeLoad_cont : ContinuousOn edgeLoad (Icc (-halfEdge) halfEdge) := by
  intro y hy
  have c : ContDiff ℝ ⊤ (fun x => cartPoint inradius x) := contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)
  have s := edge_small hy
  have f := (stationarity_field_analytic s).deriv.contDiffAt (n:=⊤) |>.restrict_scalars ℝ
  have cf := Complex.imCLM.continuous.continuousAt.comp ((f.comp y c.contDiffAt).continuousAt)
  have dy := cart_potential_deriv (hasDerivAt_const y inradius) (hasDerivAt_id y) (edge_nonzero y) s
  have cre : ContinuousAt referenceEdge y := by
    change ContinuousAt (fun x => thetaPotential (⟨inradius,x⟩:ℂ)-vertexValue) y
    simpa only [cart_mk,id_eq] using (dy.sub_const vertexValue).continuousAt
  have hpos : 0 < inradius := by unfold inradius spacing; positivity
  have hn : inradius^2+y^2 ≠ 0 := by positivity
  have cy : ContinuousAt (fun x => cartY inradius x) y := by
    unfold cartY
    change ContinuousAt (fun x => π*x-x/(inradius^2+x^2)-(deriv harmonicField (cartPoint inradius x)).im) y
    exact ((continuousAt_const.mul continuousAt_id).sub
      (continuousAt_id.div (continuousAt_const.add (continuousAt_id.pow 2)) hn)).sub cf
  apply ContinuousWithinAt.congr (f:=fun x => -2*referenceEdge x-(cartY inradius x)^2/(2*π))
    (((continuousAt_const.mul cre).sub ((cy.pow 2).div_const _)).continuousWithinAt)
  · intro x hx; rw [edgeLoad,(edgeCartesian hx).2]
  · rw [edgeLoad,(edgeCartesian hy).2]

theorem integrated_edge_load :
    (∫ θ in (-(π/6))..(π/6),edgeLoad (inradius*tan θ)*(inradius/cos θ^2))=clipRadius*edgePressure := by
  let I := Icc (-(π/6)) (π/6)
  have pos : 0 ≤ π/6 := by positivity
  have idom : uIcc (-(π/6)) (π/6) = I := uIcc_of_le (by linarith)
  have hθ (θ : ℝ) (ht : θ∈I) := facet_coordinates ht
  let f := fun θ => inradius*tan θ
  have hf (θ : ℝ) (ht : θ∈uIcc (-(π/6)) (π/6)) : HasDerivAt f (inradius/cos θ^2) θ := by
    rw [idom] at ht
    have der := (hasDerivAt_tan (hθ θ ht).1.ne').const_mul inradius
    exact der.congr_deriv (by ring)
  have cf : ContinuousOn (fun θ => inradius/cos θ^2) (uIcc (-(π/6)) (π/6)) := by
    rw [idom]; intro θ ht
    exact (continuousAt_const.div (continuous_cos.continuousAt.pow 2) (pow_ne_zero _ (hθ θ ht).1.ne')).continuousWithinAt
  have g := intervalIntegral.integral_comp_mul_deriv' (g:=edgeLoad) hf cf
    (edgeLoad_cont.mono (by rintro y ⟨θ,h,rfl⟩; rw [idom] at h; exact (hθ θ h).2.2.2.1))
  have endpoint : f (π/6)=halfEdge := by
    dsimp only [f]; rw [tan_pi_div_six,inradius_halfEdge]; field_simp [show sqrt 3≠0 by positivity]
  have lower : f (-(π/6)) = -halfEdge := by simp only [f,tan_neg,mul_neg]; exact congrArg Neg.neg endpoint
  change (∫ θ in (-(π/6))..(π/6),edgeLoad (inradius*tan θ)*(inradius/cos θ^2))=_ at g
  rw [g,endpoint,lower]
  have clip_pos : 0 < clipRadius := by unfold clipRadius radiusSq; positivity
  have b : 0 ≤ halfEdge := by unfold halfEdge; linarith [clip_pos]
  have i₁ : IntervalIntegrable edgeLoad volume (-halfEdge) 0 := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le (by linarith)]
    exact edgeLoad_cont.mono (Icc_subset_Icc le_rfl b)
  have i₂ : IntervalIntegrable edgeLoad volume 0 halfEdge := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le b]
    exact edgeLoad_cont.mono (Icc_subset_Icc (by linarith) le_rfl)
  have eq : (∫ t in (-halfEdge)..0,edgeLoad t) = ∫ t in 0..halfEdge,edgeLoad t := by
    rw [←show (∫ t in 0..halfEdge,edgeLoad (-t))=∫ t in (-halfEdge)..0,edgeLoad t by
      simpa using (intervalIntegral.integral_comp_neg (a:=0) (b:=halfEdge) edgeLoad)]
    apply intervalIntegral.integral_congr
    intro t ht; rw [uIcc_of_le b] at ht
    exact edgeLoad_even ⟨by linarith [ht.1],ht.2⟩
  rw [←intervalIntegral.integral_add_adjacent_intervals i₁ i₂,eq]
  change _ = clipRadius*((2/clipRadius)*(∫ t in 0..halfEdge,edgeLoad t))
  field_simp [clip_pos.ne'] <;> ring

end SphericalLogEnergy.Sector.Stationarity

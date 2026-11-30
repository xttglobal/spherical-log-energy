/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphericalChartGradientMetric
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section
open Real Complex Set Metric MeasureTheory Filter
open scoped Topology InnerProductSpace NNReal
namespace SphericalLogEnergy

theorem spherical_chart_ae (p q : Point) {P : Point → Prop} (h : ∀ᵐ y ∂sphereArea p, P y) :
    ∀ᵐ z : ℂ, P (chartPoint q z) := by
  rw [sphereArea_eq p q] at h
  let w (z : ℂ) : ℝ≥0 := ⟨chartAreaDensity z,sq_nonneg _⟩
  let μ := volume.withDensity (fun z : ℂ => (w z : ENNReal))
  have hh : ∀ᵐ z ∂μ, P (chartPoint q z) :=
    (Measure.tendsto_ae_map ((chartPoint_lipschitz q).continuous.measurable.aemeasurable (μ := μ))).eventually h
  have hm : Measurable (fun z : ℂ => (w z : ENNReal)) :=
    chartAreaDensity_continuous.measurable.subtype_mk.coe_nnreal_ennreal
  filter_upwards [(ae_withDensity_iff hm).mp hh] with z hz
  apply hz
  have hw : 0<w z := by change (0:ℝ)<(2/(1+‖z‖^2))^2; positivity
  exact ENNReal.coe_ne_zero.mpr hw.ne'

theorem meridianUnit_hasDerivAt (θ : ℝ) : HasDerivAt meridianUnit (I*meridianUnit θ) θ := by
  have h := (Real.hasDerivAt_cos θ).ofReal_comp.add ((Real.hasDerivAt_sin θ).ofReal_comp.mul_const I)
  apply h.congr_deriv
  apply Complex.ext <;> simp [meridianUnit,Complex.mul_re,Complex.mul_im]

def polarChart (p : Point) (u θ : ℝ) := chartPoint p (u • meridianUnit θ)

private theorem curve_in_chart {p : Point} {z : ℂ} {f : Point → ℝ} {G : Point → Space}
    (hG : IsCurveGradientAt f G (chartPoint p z)) {ζ : ℝ → ℂ} {r : ℝ} {v : ℂ}
    (he : ζ r=z) (hd : HasDerivAt ζ v r) :
    HasDerivAt (fun t => f (chartPoint p (ζ t))) ⟪chartDifferential p z v,G (chartPoint p z)⟫_ℝ r := by
  subst z
  apply hG rfl ((chartPoint_lipschitz p).continuous.continuousAt.comp hd.continuousAt)
  have hh := ((sphereEmbedding_smooth p).differentiable (by norm_num) (ζ r)).hasFDerivAt.comp_hasDerivAt r hd
  simpa only [Function.comp_def,chartDifferential,sphereEmbedding] using hh

/-- In site-centered polar coordinates, the radial and angular derivatives
of a scalar with a physical curve gradient give its complete Dirichlet density. -/
theorem polar_gradient_identity (p : Point) {u θ : ℝ} (hu : u≠0) {f : Point → ℝ} {G : Point → Space}
    (hG : IsCurveGradientAt f G (polarChart p u θ))
    (ht : ⟪G (polarChart p u θ), (polarChart p u θ : Space)⟫_ℝ=0) :
    chartAreaDensity (u • meridianUnit θ)*‖G (polarChart p u θ)‖^2 =
      (deriv (fun t => f (polarChart p t θ)) u)^2+
      (deriv (fun t => f (polarChart p u t)) θ/u)^2 := by
  let z := u • meridianUnit θ
  let e := meridianUnit θ
  have hrad := curve_in_chart hG (ζ := fun t => t • e) rfl (by simpa using (hasDerivAt_id u).smul_const e)
  have hang := curve_in_chart hG (ζ := fun t => u • meridianUnit t) rfl ((meridianUnit_hasDerivAt θ).const_smul u)
  rw [show deriv (fun t => f (polarChart p t θ)) u = _ from hrad.deriv,
    show deriv (fun t => f (polarChart p u t)) θ = _ from hang.deriv]
  have he : ‖e‖=1 := norm_meridianUnit _
  have hIe : ‖I*e‖=1 := by simp [he]
  have horth : ⟪e,I*e⟫_ℝ=0 := by
    change ((I*e)*(starRingEnd ℂ) e).re=0
    simp [Complex.mul_re,Complex.mul_im]; ring
  have hcf : 0<chartFactor z := by unfold chartFactor; positivity
  have h := tangent_frame_identity (chartPoint p z) hcf
    (by simpa only [he,mul_one] using chartDifferential_norm p z e)
    (by simpa only [hIe,mul_one] using chartDifferential_norm p z (I*e))
    (by rw [chartDifferential_inner,horth,mul_zero])
    (chartDifferential_tangent ..) (chartDifferential_tangent ..) ht
  rw [map_smul,real_inner_smul_left,mul_div_cancel_left₀ _ hu]
  exact h.symm

/-- Integrates an arbitrary measurable physical density over a true chart
and then over its positive polar radii, with spherical area and its exact Jacobian. -/
theorem spherical_polar_integral (p q : Point) {f : Point → ℝ} (hm : Measurable f) :
    (∫ y, f y ∂sphereArea p) =
      ∫ t in Ioi (0:ℝ) ×ˢ Ioo (-π) π,
        t.1*(chartAreaDensity (t.1 • meridianUnit t.2)*f (polarChart q t.1 t.2)) := by
  rw [sphereArea_eq p q,integral_sphereArea q hm]
  have h := Complex.integral_comp_polarCoord_symm (fun z => chartAreaDensity z*f (chartPoint q z))
  simpa [Complex.polarCoord_symm_apply,polarChart,meridianUnit,Complex.real_smul,mul_add,smul_eq_mul] using h.symm

end SphericalLogEnergy

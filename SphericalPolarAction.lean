/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphericalPolarGradient
import SphericalTrialCut

noncomputable section
open Set MeasureTheory Real Metric
open scoped Classical Topology InnerProductSpace
namespace SphericalLogEnergy

def polarDirichletDensity (q : Point) (f : Point → ℝ) (t : ℝ × ℝ) :=
  (deriv (fun u => f (polarChart q u t.2)) t.1)^2+
    (deriv (fun θ => f (polarChart q t.1 θ)) t.2/t.1)^2

/-- The Dirichlet integral on any physical piece of the sphere equals the
ordinary radial/angular integral. This applies to the changing cap domains
of the finite-part limit. -/
theorem spherical_polar_dirichlet (p q : Point) {U : Set Point} (hU : MeasurableSet U)
    {f : Point → ℝ} {G : Point → Space} (hm : Measurable G)
    (hh : ∀ᵐ y ∂sphereArea p, IsCurveGradientAt f G y) (ht : ∀ y, ⟪G y,(y:Space)⟫_ℝ=0) :
    (∫ y in U, ‖G y‖^2 ∂sphereArea p) =
      ∫ t in Ioi (0:ℝ) ×ˢ Ioo (-π) π, if polarChart q t.1 t.2 ∈ U then t.1*polarDirichletDensity q f t else 0 := by
  classical
  let F (z : ℂ) := if chartPoint q z ∈ U then polarDirichletDensity q f (Complex.polarCoord z) else 0
  have hid (z : ℂ) : (‖z‖ • meridianUnit z.arg) = z := by
    simpa only [meridianUnit,Complex.ofReal_cos,Complex.ofReal_sin,Complex.real_smul] using Complex.norm_mul_cos_add_sin_mul_I z
  have hchart := spherical_chart_ae (P := IsCurveGradientAt f G) p q hh
  have he : (fun z => chartAreaDensity z * U.indicator (fun y => ‖G y‖^2) (chartPoint q z)) =ᵐ[volume] F := by
    filter_upwards [hchart,volume.ae_ne (0:ℂ)] with z hz hzero
    by_cases hs : chartPoint q z ∈ U
    · have hg : IsCurveGradientAt f G (polarChart q ‖z‖ z.arg) := by rw [polarChart,hid]; exact hz
      have h := polar_gradient_identity q (norm_ne_zero_iff.mpr hzero) hg (ht _)
      simp only [polarChart,hid] at h
      simpa only [F,hs,if_true,indicator_of_mem,Complex.polarCoord_apply,polarDirichletDensity,polarChart,hid] using h
    · simp [hs,F]
  rw [←integral_indicator hU,sphereArea_eq p q,integral_sphereArea q ((hm.norm.pow_const 2).indicator hU),integral_congr_ae he]
  rw [←Complex.integral_comp_polarCoord_symm F]
  apply setIntegral_congr_fun Complex.polarCoord.open_target.measurableSet
  intro t ht
  have hp : Complex.polarCoord.symm t = t.1 • meridianUnit t.2 := by simp [Complex.real_smul,meridianUnit,mul_add]
  dsimp only [F]
  rw [Complex.polarCoord.right_inv ht,hp]
  by_cases hs : polarChart q t.1 t.2 ∈ U <;> simp [polarChart] at hs ⊢ <;> simp [hs]

def cellCut {N : ℕ} (X : Configuration N) (i : Fin N) (ε : ℝ) :=
  voronoiCell X i ∩ {y | 2*sin (ε/2)≤dist y (X i)}

theorem spherical_polar_excision {N : ℕ} (p : Point) (hN : 0<N) {X : Configuration N} (hx : Function.Injective X)
    {ε : ℝ} (hε : ε ∈ Icc 0 π) {f : Point → ℝ} {G : Point → Space} (hm : Measurable G)
    (hh : ∀ᵐ y ∂sphereArea p, IsCurveGradientAt f G y) (ht : ∀ y, ⟪G y,(y:Space)⟫_ℝ=0)
    (hi : IntegrableOn (fun y => ‖G y‖^2) (geodesicExterior X ε) (sphereArea p)) :
    (∫ y in geodesicExterior X ε, ‖G y‖^2 ∂sphereArea p) =
      ∑ i, ∫ t in Ioi (0:ℝ) ×ˢ Ioo (-π) π,
        if polarChart (-(X i)) t.1 t.2 ∈ cellCut X i ε then t.1*polarDirichletDensity (-(X i)) f t else 0 := by
  rw [integral_spherical_cell_excision p hN hx hε hi]
  apply Finset.sum_congr rfl
  intro i _
  exact spherical_polar_dirichlet p (-(X i)) ((voronoiCell_closed X i).measurableSet.inter
    (isClosed_le continuous_const (continuous_id.dist continuous_const)).measurableSet) hm hh ht

end SphericalLogEnergy

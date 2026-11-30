/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphericalChartDifferentiation

noncomputable section
open MeasureTheory Set Filter Metric Real InnerProductSpace
open scoped Topology NNReal InnerProductSpace
namespace SphericalLogEnergy

private def rawField (p : Point) (f : Point → ℝ) (y : Point) : Space :=
  (toDual ℝ Space).symm ((fderiv ℝ (f ∘ chartPoint p) (coordinateExtension p y)).comp
    (fderiv ℝ (coordinateExtension p) (y:Space)))

private def tangentPart (y : Point) (u : Space) := u - ⟪u,(y:Space)⟫_ℝ • (y:Space)

private theorem tangentPart_normal (y : Point) (u : Space) : ⟪tangentPart y u,(y:Space)⟫_ℝ = 0 := by
  simp [tangentPart,inner_sub_left,real_inner_smul_left,norm_eq_of_mem_sphere]

private theorem tangentPart_bound (y : Point) (u : Space) : ‖tangentPart y u‖ ≤ 2*‖u‖ := by
  apply (norm_sub_le ..).trans
  rw [norm_smul,norm_eq_of_mem_sphere,mul_one]
  have h := abs_real_inner_le_norm u (y:Space)
  rw [norm_eq_of_mem_sphere,mul_one] at h
  rw [Real.norm_eq_abs]
  linarith

private theorem rawField_measurable (p : Point) (f : Point → ℝ) : Measurable (rawField p f) := by
  unfold rawField
  apply (toDual ℝ Space).symm.continuous.measurable.comp
  have hc : Continuous (fun t : (ℂ →L[ℝ] ℝ) × (Space →L[ℝ] ℂ) => t.1.comp t.2) := continuous_fst.clm_comp continuous_snd
  exact hc.measurable.comp (((measurable_fderiv ℝ (f ∘ chartPoint p)).comp
    ((coordinateExtension_measurable p).comp measurable_subtype_coe)).prodMk
      ((measurable_fderiv ℝ (coordinateExtension p)).comp measurable_subtype_coe))

private theorem hemisphere_bound (p : Point) {f : Point → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) :
    ∃ M : ℝ, ∀ y : Point, ⟪(p:Space),(y:Space)⟫_ℝ ≤ 0 → ‖rawField p f y‖ ≤ M := by
  let K := {y : Point | ⟪(p:Space),(y:Space)⟫_ℝ ≤ 0}
  have hK : IsCompact K := (isClosed_le (continuous_const.inner continuous_subtype_val) continuous_const).isCompact
  have hc : ContinuousOn (fun y : Point => ‖fderiv ℝ (coordinateExtension p) (y:Space)‖) K := by
    intro y hy
    have hn : ⟪(p:Space),(y:Space)⟫_ℝ ≠ 1 := ne_of_lt (lt_of_le_of_lt hy zero_lt_one)
    exact ((((coordinateExtension_smooth p hn).continuousAt_fderiv (by norm_num)).comp
      continuous_subtype_val.continuousAt).norm).continuousWithinAt
  obtain ⟨M,hM⟩ := (hK.image_of_continuousOn hc).bddAbove
  refine ⟨((L*2 : ℝ≥0):ℝ)*M, ?_⟩
  intro y hy
  dsimp only [rawField]
  rw [LinearIsometryEquiv.norm_map]
  apply (ContinuousLinearMap.opNorm_comp_le ..).trans
  apply mul_le_mul (norm_fderiv_le_of_lipschitz ℝ (hf.comp (chartPoint_lipschitz p)))
    (hM ⟨y,hy,rfl⟩) (norm_nonneg _) (by positivity)

private theorem represents_derivative (p : Point) {f : Point → ℝ} {γ : ℝ → Point} {r : ℝ} {v : Space}
    (hγ : HasDerivAt (fun t => (γ t:Space)) v r) (hc : ContinuousAt γ r)
    (hside : ⟪(p:Space),(γ r:Space)⟫_ℝ ≤ 0) (hreg : γ r ∈ chartRegular p f) :
    HasDerivAt (fun t => f (γ t)) ⟪v,tangentPart (γ r) (rawField p f (γ r))⟫_ℝ r := by
  have hne : γ r ≠ p := by
    rintro h
    rw [h] at hside
    simp [norm_eq_of_mem_sphere] at hside
    linarith
  have hnorm (t : ℝ) : ‖(γ t:Space)‖^2=1 := by simp [norm_eq_of_mem_sphere]
  have ht : ⟪v,(γ r:Space)⟫_ℝ = 0 := by
    have h := hγ.norm_sq
    simp_rw [hnorm] at h
    have ht := h.unique (hasDerivAt_const r 1)
    rw [real_inner_comm]
    linarith
  have hU := (coordinateExtension_smooth p (ne_of_lt (lt_of_le_of_lt hside zero_lt_one))).differentiableAt (by norm_num)
  have hF : DifferentiableAt ℝ (f ∘ chartPoint p) (coordinateExtension p (γ r)) := hreg
  have h := ((hF.hasFDerivAt.comp _ hU.hasFDerivAt).comp_hasDerivAt r hγ)
  have he : (fun t => f (γ t)) =ᶠ[𝓝 r] (fun t => (f ∘ chartPoint p) (coordinateExtension p (γ t))) := by
    filter_upwards [hc.tendsto.eventually (eventually_ne_nhds hne)] with t hn
    simp [chartPoint_coordinateExtension p _ hn]
  apply (h.congr_of_eventuallyEq he).congr_deriv
  rw [tangentPart,inner_sub_right,real_inner_smul_right,ht,mul_zero,sub_zero,real_inner_comm]
  exact (toDual_symm_apply (𝕜 := ℝ)).symm

/-- At a regular point every differentiable spherical curve pairs with the same
physical tangent vector. -/
def IsCurveGradientAt (f : Point → ℝ) (G : Point → Space) (y : Point) :=
  ∀ {γ : ℝ → Point} {r : ℝ} {v : Space}, γ r = y → ContinuousAt γ r →
    HasDerivAt (fun t => (γ t:Space)) v r → HasDerivAt (fun t => f (γ t)) ⟪v,G y⟫_ℝ r

/-- A Borel full-area set supports the actual tangent gradient simultaneously
for every differentiable curve, including the radial and angular chart lines. -/
theorem exists_spherical_curve_gradient (p : Point) {f : Point → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) :
    ∃ G : Point → Space, Measurable G ∧ (∃ B : ℝ, ∀ y, ‖G y‖ ≤ B) ∧
      (∀ y, ⟪G y,(y:Space)⟫_ℝ = 0) ∧ ∃ s : Set Point, MeasurableSet s ∧
        (∀ᵐ y ∂sphereArea p, y ∈ s) ∧ ∀ y ∈ s, IsCurveGradientAt f G y := by
  let s := {y : Point | ⟪(p:Space),(y:Space)⟫_ℝ ≤ 0}
  let A (y : Point) := if y ∈ s then rawField p f y else rawField (-p) f y
  let G (y : Point) := tangentPart y (A y)
  have hs : MeasurableSet s := (isClosed_le (continuous_const.inner continuous_subtype_val) continuous_const).measurableSet
  have hA : Measurable A := Measurable.ite hs (rawField_measurable p f) (rawField_measurable (-p) f)
  have hm : Measurable G := hA.sub (((continuous_inner (𝕜 := ℝ)).measurable.comp (hA.prodMk measurable_subtype_coe)).smul measurable_subtype_coe)
  obtain ⟨M,hM⟩ := hemisphere_bound p hf
  obtain ⟨N,hN⟩ := hemisphere_bound (-p) hf
  have hneg {y : Point} (hy : y ∉ s) : ⟪((-p):Point).val,(y:Space)⟫_ℝ ≤ 0 := by
    rw [coe_neg_sphere,inner_neg_left]
    exact neg_nonpos.mpr (le_of_lt (not_le.mp hy))
  refine ⟨G,hm,⟨2*max M N,fun y => (tangentPart_bound y _).trans (by
    by_cases hy : y ∈ s
    · simp only [A,if_pos hy]; linarith [hM y hy,le_max_left M N]
    · simp only [A,if_neg hy]; linarith [hN y (hneg hy),le_max_right M N])⟩,
    fun y => tangentPart_normal y _,?_⟩
  let good := chartRegular p f ∩ chartRegular (-p) f
  have hg : ∀ᵐ y ∂sphereArea p, y ∈ good := by
    have hb : ∀ᵐ y ∂sphereArea p, y ∈ chartRegular (-p) f := by rw [sphereArea_eq p (-p)]; exact chartRegular_ae (-p) hf
    exact (chartRegular_ae p hf).and hb
  refine ⟨good,(chartRegular_measurable p f).inter (chartRegular_measurable (-p) f),hg,?_⟩
  intro _ hy γ r v he hc hd
  subst_vars
  by_cases hs : γ r ∈ s
  · simpa only [G,A,if_pos hs] using represents_derivative p hd hc hs hy.1
  · simpa only [G,A,if_neg hs] using represents_derivative (-p) hd hc (hneg hs) hy.2

theorem curveGradient_meridian (p : Point) {f : Point → ℝ} {G : Point → Space} {s : Set Point}
    (hm : MeasurableSet s) (ha : ∀ᵐ y ∂sphereArea p, y ∈ s) (h : ∀ y ∈ s, IsCurveGradientAt f G y) :
    HasMeridianGradient f G := by
  intro x
  have hg : ∀ᵐ y ∂sphereArea x, y ∈ s := by rwa [sphereArea_eq x p]
  filter_upwards [sphereArea_ae_meridians x hm hg] with θ hθ
  filter_upwards [hθ,ae_restrict_mem measurableSet_Ioi] with r hy hr
  let γ := meridianPoint x (meridianUnit θ)
  have hc : Continuous γ := (oppositeChart_lipschitz x).continuous.comp (continuous_id.smul continuous_const)
  exact h _ hy rfl hc.continuousAt (meridian_hasDerivAt x (norm_meridianUnit θ) (show 0<r from hr))

/-- Every Lipschitz regular correction has a bounded measurable physical
tangential gradient representing its derivative on the meridians of every site. -/
theorem exists_bounded_spherical_gradient (p : Point) {f : Point → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) :
    ∃ G : Point → Space, Measurable G ∧ (∃ B : ℝ, ∀ y, ‖G y‖ ≤ B) ∧
      (∀ y, ⟪G y,(y:Space)⟫_ℝ = 0) ∧ HasMeridianGradient f G := by
  obtain ⟨G,hm,hb,ht,s,hs,ha,hG⟩ := exists_spherical_curve_gradient p hf
  exact ⟨G,hm,hb,ht,curveGradient_meridian p hs ha hG⟩

end SphericalLogEnergy

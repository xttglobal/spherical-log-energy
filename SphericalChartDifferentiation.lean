/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphericalGradientGreen
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.Dual

noncomputable section
open MeasureTheory Set Filter Metric Real Complex Submodule
open scoped Topology NNReal InnerProductSpace
namespace SphericalLogEnergy

private theorem ae_opposite_chart (p : Point) {s : Set Point} (hs : MeasurableSet s)
    (h : ∀ᵐ y ∂sphereArea p, y ∈ s) : ∀ᵐ z : ℂ, oppositeChart p z ∈ s := by
  let f (y : Point) := sᶜ.indicator (fun _ => (1:ℝ)) y
  have hf : Measurable f := measurable_const.indicator hs.compl
  have hzero : (∫ y, f y ∂sphereArea p) = 0 := by
    have e : f =ᵐ[sphereArea p] 0 := h.mono (fun y hy => by simp [f,hy])
    rw [integral_congr_ae e]
    simp
  have e := (opposite_integral_sphereArea p hf).symm.trans hzero
  have hi : Integrable (fun z => chartAreaDensity z * f (oppositeChart p z)) :=
    chartAreaDensity_integrable.mul_bdd (hf.comp (oppositeChart_lipschitz _).continuous.measurable).aestronglyMeasurable
      (ae_of_all _ (fun z => (show ‖f (oppositeChart p z)‖≤1 by by_cases h : oppositeChart p z ∈ s <;> simp [f,h])))
  have hn (z : ℂ) : 0 ≤ chartAreaDensity z*f (oppositeChart p z) := by
    apply mul_nonneg (sq_nonneg _); exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have ha := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hn) hi).mp e
  filter_upwards [ha] with z hz
  by_contra hh
  have hpos : 0 < chartAreaDensity z := by unfold chartAreaDensity; positivity
  simpa [f,hh,hpos.ne'] using hz

/-- A surface null set is avoided on almost every radius and longitude of
every site-centered meridian chart. -/
theorem sphereArea_ae_meridians (p : Point) {s : Set Point} (hs : MeasurableSet s)
    (h : ∀ᵐ y ∂sphereArea p, y ∈ s) :
    ∀ᵐ θ ∂volume.restrict (Ioo (-π) π), ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)),
      meridianPoint p (meridianUnit θ) r ∈ s := by
  let f (z : ℂ) := (oppositeChart p ⁻¹' sᶜ).indicator (fun _ => (1:ENNReal)) z
  have hf : Measurable f := measurable_const.indicator ((oppositeChart_lipschitz _).continuous.measurable hs.compl)
  have hz : f =ᵐ[volume] 0 := (ae_opposite_chart p hs h).mono (fun z hz => by simp [f,hz])
  have h0 : (∫⁻ z, f z) = 0 := by simp [lintegral_congr_ae hz]
  have hh := (Complex.lintegral_comp_polarCoord_symm f).trans h0
  have he (t : ℝ × ℝ) : Complex.polarCoord.symm t = t.1 • meridianUnit t.2 := by
    simp [Complex.polarCoord_symm_apply,meridianUnit,Complex.real_smul,mul_add]
  have huc : Continuous meridianUnit := by unfold meridianUnit; fun_prop
  have hpc : Continuous (fun t : ℝ × ℝ => t.1 • meridianUnit t.2) :=
    continuous_fst.smul (huc.comp continuous_snd)
  simp_rw [he,smul_eq_mul] at hh
  have hm : Measurable (fun t : ℝ × ℝ => ENNReal.ofReal t.1*f (t.1 • meridianUnit t.2)) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul (hf.comp hpc.measurable)
  have ha := (lintegral_eq_zero_iff hm).mp hh
  change _ =ᵐ[volume.restrict (Ioi (0:ℝ) ×ˢ Ioo (-π) π)] 0 at ha
  rw [Measure.volume_eq_prod,← Measure.prod_restrict] at ha
  have hk : ∀ᵐ t ∂(volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioo (-π) π)),
      meridianPoint p (meridianUnit t.2) t.1 ∈ s := by
    have ht : ∀ᵐ t ∂(volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioo (-π) π)), t.1 ∈ Ioi (0:ℝ) :=
      Measure.quasiMeasurePreserving_fst.tendsto_ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [ha,ht] with t hz hr
    by_contra hex
    have hpos : 0 < ENNReal.ofReal t.1 := ENNReal.ofReal_pos.mpr hr
    change oppositeChart p (t.1 • meridianUnit t.2) ∉ s at hex
    exact hex (by simpa [f,hpos.ne'] using hz)
  exact (Measure.ae_ae_comm (p := fun r θ => meridianPoint p (meridianUnit θ) r ∈ s) (hs.preimage ((oppositeChart_lipschitz p).continuous.comp hpc).measurable)).mp (Measure.ae_ae_of_ae_prod hk)

def coordinateExtension (p : Point) (v : Space) : ℂ :=
  (tangentPlane p).symm ((2:ℝ)⁻¹ • stereoToFun (p:Space) v)

theorem coordinateExtension_chartPoint (p : Point) (z : ℂ) :
    coordinateExtension p (chartPoint p z) = z := by
  unfold coordinateExtension chartPoint
  rw [stereo_right_inv,smul_smul,inv_mul_cancel₀ (by norm_num),one_smul,LinearIsometryEquiv.symm_apply_apply]

theorem chartPoint_coordinateExtension (p y : Point) (hy : y ≠ p) :
    chartPoint p (coordinateExtension p y) = y := by
  obtain ⟨z,rfl⟩ := exists_chartPoint p y hy
  rw [coordinateExtension_chartPoint]

theorem coordinateExtension_measurable (p : Point) : Measurable (coordinateExtension p) := by
  unfold coordinateExtension stereoToFun
  fun_prop

theorem coordinateExtension_smooth (p : Point) {v : Space} (hv : ⟪(p:Space),v⟫_ℝ ≠ 1) :
    ContDiffAt ℝ 2 (coordinateExtension p) v := by
  unfold coordinateExtension stereoToFun
  apply (tangentPlane p).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp v
  apply ContDiffAt.const_smul
  apply (contDiffAt_const.div (contDiffAt_const.sub (innerSL ℝ (p:Space)).contDiff.contDiffAt)
    (sub_ne_zero.mpr hv.symm)).smul
  exact (ℝ ∙ (p:Space))ᗮ.orthogonalProjectionOnto.contDiff.contDiffAt

def chartRegular (p : Point) (f : Point → ℝ) :=
  {y : Point | DifferentiableAt ℝ (f ∘ chartPoint p) (coordinateExtension p y)}

theorem chartRegular_measurable (p : Point) (f : Point → ℝ) : MeasurableSet (chartRegular p f) :=
  (measurableSet_of_differentiableAt ℝ (f ∘ chartPoint p)).preimage
    ((coordinateExtension_measurable p).comp measurable_subtype_coe)

theorem chartRegular_ae (p : Point) {f : Point → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) :
    ∀ᵐ y ∂sphereArea p, y ∈ chartRegular p f := by
  unfold sphereArea
  apply (ae_map_iff (p := fun y => y ∈ chartRegular p f) (chartPoint_lipschitz p).continuous.measurable.aemeasurable (chartRegular_measurable p f)).mpr
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [(hf.comp (chartPoint_lipschitz p)).ae_differentiableAt (μ := (volume:Measure ℂ))] with z hz
  change DifferentiableAt ℝ (f ∘ chartPoint p) (coordinateExtension p (chartPoint p z))
  rw [coordinateExtension_chartPoint]
  exact hz

end SphericalLogEnergy

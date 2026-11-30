/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphericalPolarAction
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology NNReal ENNReal
namespace SphericalLogEnergy

def polarDomain : Set (ℝ × ℝ) := Ioi (0:ℝ) ×ˢ Ioo (-π) π

def polarChartWeight (t : ℝ × ℝ) : ℝ≥0 := (Real.toNNReal t.1) *
  ⟨chartAreaDensity (t.1 • meridianUnit t.2),sq_nonneg _⟩

private theorem polarCoord_continuous : Continuous (fun (t : ℝ × ℝ) => t.1 • meridianUnit t.2) :=
  continuous_fst.smul ((continuous_iff_continuousAt.mpr (fun θ => (meridianUnit_hasDerivAt θ).continuousAt)).comp continuous_snd)

theorem polarChartWeight_measurable : Measurable polarChartWeight :=
  (measurable_fst.real_toNNReal).mul ((chartAreaDensity_continuous.comp polarCoord_continuous).measurable.subtype_mk)

theorem polarChart_continuous (q : Point) : Continuous (fun t : ℝ × ℝ => polarChart q t.1 t.2) :=
  (chartPoint_lipschitz q).continuous.comp polarCoord_continuous

/-- The whole physical spherical measure is the push-forward of the exact
polar weight on the open longitude strip, including all null seams and poles. -/
theorem sphereArea_polar_map (p q : Point) :
    sphereArea p = Measure.map (fun t : ℝ × ℝ => polarChart q t.1 t.2)
      ((volume.restrict polarDomain).withDensity fun t => (polarChartWeight t : ℝ≥0∞)) := by
  rw [sphereArea_eq p q]
  apply Measure.ext_of_lintegral
  intro f hf
  let w (z : ℂ) : ℝ≥0 := ⟨chartAreaDensity z,sq_nonneg _⟩
  have hwm : Measurable (fun z => (w z : ℝ≥0∞)) := chartAreaDensity_continuous.measurable.subtype_mk.coe_nnreal_ennreal
  change (∫⁻ y, f y ∂Measure.map (chartPoint q) (volume.withDensity fun z => (w z:ℝ≥0∞)))=_
  rw [lintegral_map hf (chartPoint_lipschitz q).continuous.measurable,
    lintegral_withDensity_eq_lintegral_mul _ (g := fun z => f (chartPoint q z)) hwm (hf.comp (chartPoint_lipschitz q).continuous.measurable),
    lintegral_map hf (polarChart_continuous q).measurable,lintegral_withDensity_eq_lintegral_mul _ (g := fun t => f (polarChart q t.1 t.2))
       polarChartWeight_measurable.coe_nnreal_ennreal (hf.comp (polarChart_continuous q).measurable)]
  simp only [Pi.mul_apply]
  rw [←Complex.lintegral_comp_polarCoord_symm (fun z => (w z:ℝ≥0∞)*f (chartPoint q z))]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi.prod measurableSet_Ioo)] with t ht
  have he : Complex.polarCoord.symm t=t.1 • meridianUnit t.2 := by
    simp [Complex.polarCoord_symm_apply,meridianUnit,Complex.real_smul,mul_add]
  simp only [he,polarChartWeight,polarChart,ENNReal.coe_mul,ENNReal.ofReal,smul_eq_mul,mul_assoc]
  rfl

theorem sphere_polar_ae {P : Point → Prop} (p q : Point) (h : ∀ᵐ y ∂sphereArea p, P y) :
    ∀ᵐ t ∂volume.restrict polarDomain, P (polarChart q t.1 t.2) := by
  rw [sphereArea_polar_map p q] at h
  have hh := (Measure.tendsto_ae_map (polarChart_continuous q).measurable.aemeasurable).eventually h
  filter_upwards [(ae_withDensity_iff polarChartWeight_measurable.coe_nnreal_ennreal).mp hh,
    ae_restrict_mem (μ := volume) (measurableSet_Ioi.prod measurableSet_Ioo)] with t ht hmem
  apply ht
  apply ENNReal.coe_ne_zero.mpr
  apply mul_ne_zero ((Real.toNNReal_pos.mpr hmem.1).ne')
  apply NNReal.coe_ne_zero.mp
  change chartAreaDensity _≠0
  unfold chartAreaDensity
  positivity

theorem sphere_polar_integrable {f : Point → ℝ} (p q : Point) (hm : Measurable f) (hi : Integrable f (sphereArea p)) :
    IntegrableOn (fun t : ℝ × ℝ => t.1*(chartAreaDensity (t.1 • meridianUnit t.2)*f (polarChart q t.1 t.2))) polarDomain := by
  rw [sphereArea_polar_map p q,integrable_map_measure hm.aestronglyMeasurable (polarChart_continuous q).measurable.aemeasurable,
    integrable_withDensity_iff_integrable_smul polarChartWeight_measurable] at hi
  apply hi.congr
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi.prod measurableSet_Ioo)] with t ht
  change (polarChartWeight t : ℝ)*f (polarChart q t.1 t.2)=_
  simp only [polarChartWeight,NNReal.coe_mul,Real.coe_toNNReal t.1 (show 0<t.1 from ht.1).le,mul_assoc]
  rfl

/-- Fubini with longitude outermost, so a different clipped radius and a
different physical profile may be integrated on every actual ray. -/
theorem sphere_polar_fubini (p q : Point) {f : Point → ℝ} (hm : Measurable f) (hi : Integrable f (sphereArea p)) :
    (∫ y, f y ∂sphereArea p)=∫ θ in Ioo (-π) π, ∫ s in Ioi (0:ℝ),
      s*(chartAreaDensity (s • meridianUnit θ)*f (polarChart q s θ)) := by
  let F := fun t : ℝ × ℝ => t.1*(chartAreaDensity (t.1 • meridianUnit t.2)*f (polarChart q t.1 t.2))
  have hF := sphere_polar_integrable p q hm hi
  change IntegrableOn F (Ioi (0:ℝ) ×ˢ Ioo (-π) π) at hF
  rw [spherical_polar_integral p q hm,Measure.volume_eq_prod]
  rw [←setIntegral_prod_swap (μ := volume) (ν := volume) (Ioi (0:ℝ)) (Ioo (-π) π) F]
  apply setIntegral_prod
  rw [IntegrableOn,←Measure.prod_restrict]
  apply (integrable_swap_iff (f := F)).mpr
  rwa [Measure.prod_restrict,←Measure.volume_eq_prod]

end SphericalLogEnergy

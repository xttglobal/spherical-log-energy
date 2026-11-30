/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReferenceSector
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
namespace SphericalLogEnergy.Sector
open Real MeasureTheory Set
open scoped ENNReal

theorem reference_polarCoord (p : ℝ × ℝ) : Complex.polarCoord.symm p = polarPoint p.1 p.2 := by
  rw [Complex.polarCoord_symm_apply,polarPoint,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]

theorem reference_polar_fubini {f : ℂ → ℝ} (hm : Measurable f) (hi : Integrable f) :
    (∫ z, f z)=(∫ θ in Ioo (-π) π, ∫ r in Ioi (0:ℝ), r*f (polarPoint r θ)) ∧
    IntegrableOn (fun θ => ∫ r in Ioi (0:ℝ), r*f (polarPoint r θ)) (Ioo (-π) π) := by
  let F (p : ℝ × ℝ) := p.1*f (polarPoint p.1 p.2)
  have pcont : Continuous (fun p : ℝ × ℝ => polarPoint p.1 p.2) := by unfold polarPoint; fun_prop
  have hF : IntegrableOn F (Ioi (0:ℝ) ×ˢ Ioo (-π) π) := by
    refine ⟨(measurable_fst.mul (hm.comp pcont.measurable)).aestronglyMeasurable,?_⟩
    change (∫⁻ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π, ‖F p‖ₑ)<∞
    rw [←show (∫⁻ z, ‖f z‖ₑ) = ∫⁻ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π, ‖F p‖ₑ by
      rw [←Complex.lintegral_comp_polarCoord_symm (fun z => ‖f z‖ₑ)]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
      change ENNReal.ofReal p.1 * ‖f (Complex.polarCoord.symm p)‖ₑ = ‖p.1*f (polarPoint p.1 p.2)‖ₑ
      rw [reference_polarCoord,Real.enorm_eq_ofReal_abs _,Real.enorm_eq_ofReal_abs _,abs_mul,
        abs_of_pos (show 0<p.1 from hp.1),ENNReal.ofReal_mul (show 0<p.1 from hp.1).le]]
    exact hi.hasFiniteIntegral
  have hFp : Integrable F ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioo (-π) π))) := by
    rwa [Measure.prod_restrict,←Measure.volume_eq_prod]
  refine ⟨?_,hFp.integral_prod_right⟩
  rw [←Complex.integral_comp_polarCoord_symm f]
  change (∫ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π, p.1 • f (Complex.polarCoord.symm p))=_
  simp_rw [reference_polarCoord,smul_eq_mul]
  change (∫ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π, F p)=_
  rw [Measure.volume_eq_prod,←Measure.prod_restrict]
  exact integral_prod_symm F hFp

end SphericalLogEnergy.Sector

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphericalDirichletPole
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

noncomputable section
open MeasureTheory Set Metric Real Complex NormedSpace
open scoped InnerProductSpace
namespace SphericalLogEnergy

instance sphereArea_isFinite (p : Point) : IsFiniteMeasure (sphereArea p) := by
  refine ⟨lt_top_iff_ne_top.mpr ?_⟩
  intro h
  have q := sphereArea_total p
  rw [Measure.real,h,ENNReal.toReal_top] at q
  linarith [Real.pi_pos]

private theorem distanceLaw_eq (p q x : Point) :
    Measure.map (fun y => dist y x) (sphereArea p) =
      Measure.map (fun y => dist y x) (sphereArea q) := by
  apply Measure.ext
  intro s hs
  have hf : Measurable (s.indicator (fun _ : ℝ => (1:ℝ))) := measurable_const.indicator hs
  have h := (radial_kernel_area p x _ hf).trans (radial_kernel_area q x _ hf).symm
  have g (a : Point) : (∫ y, s.indicator (fun _ : ℝ => (1:ℝ)) (dist y x) ∂sphereArea a) =
      ((sphereArea a).map (fun y => dist y x)).real s := by
    rw [← integral_map (φ := fun y : Point => dist y x) (μ := sphereArea a) (f := s.indicator (fun _ : ℝ => (1:ℝ)))
      (continuous_id.dist continuous_const).measurable.aemeasurable hf.aestronglyMeasurable,
      integral_indicator hs]
    simp [Measure.real]
  rw [g,g] at h
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h

/-- The surface measure determined by the stereographic chord metric is independent
of the omitted point and of its tangent-plane coordinates. -/
theorem sphereArea_eq (p q : Point) : sphereArea p = sphereArea q := by
  apply (MeasurableEmbedding.subtype_coe (isClosed_sphere (x := (0:Space)) (ε := 1)).measurableSet).map_injective
  apply Measure.ext_of_charFun
  funext v
  let x : Point := if hv : v=0 then p else ⟨normalize v, by
    rw [mem_sphere_zero_iff_norm]; exact norm_normalize hv⟩
  have h (y : Point) : ⟪(y:Space),v⟫_ℝ = ‖v‖*(1-dist y x^2/2) := by
    by_cases hv : v=0
    · simp [hv]
    have he := spherical_chord_sq x y
    have hvx : ‖v‖ • (x:Space) = v := by simpa [x,hv] using norm_smul_normalize v
    calc _ = ⟪(y:Space),‖v‖ • (x:Space)⟫_ℝ := by rw [hvx]
         _ = _ := by rw [real_inner_smul_right]; congr 1; linarith
  let F (t : ℝ) : ℂ := Complex.exp (((‖v‖*(1-t^2/2):ℝ):ℂ)*I)
  have hF : Continuous F := by unfold F; fun_prop
  have charval (a : Point) : charFun ((sphereArea a).map (Subtype.val : Point → Space)) v =
      ∫ t, F t ∂(Measure.map (fun y => dist y x) (sphereArea a)) := by
    rw [charFun_apply,integral_map measurable_subtype_coe.aemeasurable (by fun_prop),
      integral_map (φ := fun y : Point => dist y x) (continuous_id.dist continuous_const).measurable.aemeasurable hF.aestronglyMeasurable]
    simp only [h,F]
  rw [charval,charval,distanceLaw_eq p q x]

end SphericalLogEnergy

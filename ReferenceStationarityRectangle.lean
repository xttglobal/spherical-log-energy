/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReferenceStationarityCalculus
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

noncomputable section
namespace SphericalLogEnergy.Sector.Stationarity
open Set Filter MeasureTheory
open scoped Topology ContDiff

abbrev ParameterRectangle := ℝ × ℝ
def rectangle : Set ParameterRectangle := Icc (-1) 1 ×ˢ Icc 0 1
def rectangleIntegral (F : ParameterRectangle → ℝ) :=
  ∫ u in (-1:ℝ)..1, ∫ s in (0:ℝ)..1, F (u,s)
def partialAlong (F : ParameterRectangle → ℝ) (v : ParameterRectangle) (p : ParameterRectangle) :=
  fderiv ℝ F p v
abbrev du (F : ParameterRectangle → ℝ) := partialAlong F (1,0)
abbrev ds (F : ParameterRectangle → ℝ) := partialAlong F (0,1)

theorem partial_smooth {F : ParameterRectangle → ℝ} {p : ParameterRectangle}
    (h : ContDiffAt ℝ ⊤ F p) (v : ParameterRectangle) :
    ContDiffAt ℝ ⊤ (partialAlong F v) p :=
  (h.fderiv_right (m:=⊤) (by simp)).clm_apply contDiffAt_const

private theorem second_partial {F : ParameterRectangle → ℝ} {p : ParameterRectangle}
    (h : ContDiffAt ℝ ⊤ F p) (a b : ParameterRectangle) :
    partialAlong (partialAlong F a) b p = fderiv ℝ (fderiv ℝ F) p b a := by
  let e := ContinuousLinearMap.apply ℝ ℝ a
  have hd := e.hasFDerivAt.comp p ((h.fderiv_right (m:=1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  exact DFunLike.congr_fun hd.fderiv b

theorem mixed_partial {F : ParameterRectangle → ℝ} {p : ParameterRectangle}
    (h : ContDiffAt ℝ ⊤ F p) : ds (du F) p = du (ds F) p := by
  rw [show ds (du F) p = _ from second_partial h (1,0) (0,1),
    show du (ds F) p = _ from second_partial h (0,1) (1,0)]
  exact h.isSymmSndFDerivAt (by simp) _ _

theorem rect_fubini {F : ParameterRectangle → ℝ} (h : ContinuousOn F rectangle) :
    rectangleIntegral F = ∫ s in (0:ℝ)..1, ∫ u in (-1:ℝ)..1,F (u,s) := by
  apply intervalIntegral_intervalIntegral_swap
  have hint := h.integrableOn_compact (μ:=volume) (isCompact_Icc.prod isCompact_Icc)
  apply hint.mono_set
  rw [uIoc_of_le (by norm_num : (-1:ℝ)≤1),uIoc_of_le (by norm_num : (0:ℝ)≤1)]
  exact Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self

theorem rect_value {F : ParameterRectangle → ℝ} (h : ContinuousOn F rectangle) :
    rectangleIntegral F = ∫ p in rectangle, F p := by
  have hi := h.integrableOn_compact (μ:=volume) (isCompact_Icc.prod isCompact_Icc)
  change Integrable F (volume.restrict (Icc (-1) 1 ×ˢ Icc 0 1)) at hi
  change rectangleIntegral F = ∫ p in Icc (-1) 1 ×ˢ Icc 0 1, F p
  rw [Measure.volume_eq_prod,← Measure.prod_restrict] at hi ⊢
  rw [integral_prod _ hi]
  simp only [rectangleIntegral,intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1),
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),integral_Icc_eq_integral_Ioc]

theorem rect_congr {F G : ParameterRectangle → ℝ} (h : ∀ p ∈ rectangle, F p=G p) :
    rectangleIntegral F = rectangleIntegral G := by
  apply intervalIntegral.integral_congr
  intro u hu; apply intervalIntegral.integral_congr
  intro s hs
  exact h _ ⟨by simpa only [uIcc_of_le (by norm_num : (-1:ℝ)≤1)] using hu,
    by simpa only [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using hs⟩

theorem rect_sub {F G : ParameterRectangle → ℝ} (h : ContinuousOn F rectangle) (g : ContinuousOn G rectangle) :
    rectangleIntegral (fun p => F p-G p) = rectangleIntegral F-rectangleIntegral G := by
  rw [rect_value (F:=fun p => F p-G p) (h.sub g),rect_value h,rect_value g]
  exact integral_sub (h.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)) (g.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))

private theorem along_u {F : ParameterRectangle → ℝ} {u s : ℝ} (h : DifferentiableAt ℝ F (u,s)) :
    HasDerivAt (fun v => F (v,s)) (du F (u,s)) u := velocity_hasDeriv h
private theorem along_s {F : ParameterRectangle → ℝ} {u s : ℝ} (h : DifferentiableAt ℝ F (u,s)) :
    HasDerivAt (fun v => F (u,v)) (ds F (u,s)) s :=
  h.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s u).prodMk (hasDerivAt_id s))

/-- Green's identity on the fixed polar parameter rectangle. The orientation of
the two radial sides is explicit, and the bottom side is kept for the apex. -/
theorem rectangle_green (D G : ParameterRectangle → ℝ)
    (hD : ∀ p∈rectangle, ContDiffAt ℝ ⊤ D p) (hG : ∀ p∈rectangle, ContDiffAt ℝ ⊤ G p) :
    rectangleIntegral (fun p => ds D p*du G p-du D p*ds G p) =
      (∫ u in (-1:ℝ)..1, D (u,1)*du G (u,1)-D (u,0)*du G (u,0)) -
      ∫ s in (0:ℝ)..1, D (1,s)*ds G (1,s)-D (-1,s)*ds G (-1,s) := by
  let U := fun p : ParameterRectangle => D p*du G p
  let S := fun p : ParameterRectangle => D p*ds G p
  have hU (p) (hp : p∈rectangle) : ContDiffAt ℝ ⊤ U p := (hD p hp).mul (partial_smooth (hG p hp) _)
  have hS (p) (hp : p∈rectangle) : ContDiffAt ℝ ⊤ S p := (hD p hp).mul (partial_smooth (hG p hp) _)
  have cU : ContinuousOn (ds U) rectangle := fun p hp => (partial_smooth (hU p hp) _).continuousAt.continuousWithinAt
  have cS : ContinuousOn (du S) rectangle := fun p hp => (partial_smooth (hS p hp) _).continuousAt.continuousWithinAt
  have eq (p : ParameterRectangle) (hp : p∈rectangle) :
      ds D p*du G p-du D p*ds G p = ds U p-du S p := by
    have dm := (hD p hp).differentiableAt (by simp)
    have gu := (partial_smooth (hG p hp) (1,0)).differentiableAt (by simp)
    have gs := (partial_smooth (hG p hp) (0,1)).differentiableAt (by simp)
    have h₁ := DFunLike.congr_fun (dm.hasFDerivAt.mul gu.hasFDerivAt).fderiv (0,1)
    have h₂ := DFunLike.congr_fun (dm.hasFDerivAt.mul gs.hasFDerivAt).fderiv (1,0)
    change ds U p = _ at h₁
    change du S p = _ at h₂
    rw [h₁,h₂]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    change _ = D p * ds (du G) p + du G p * ds D p - (D p * du (ds G) p + ds G p * du D p)
    rw [mixed_partial (hG p hp)]; ring
  rw [rect_congr eq,rect_sub cU cS,rect_fubini cS]
  congr 1
  · apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by norm_num : (-1:ℝ)≤1)] at hu
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun s => U (u,s))
    · intro s hs
      rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hs
      exact along_s ((hU _ ⟨hu,hs⟩).differentiableAt (by simp))
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)]
      exact cU.comp (continuous_const.prodMk continuous_id).continuousOn (fun s hs => ⟨hu,hs⟩)
  · apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hs
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun u => S (u,s))
    · intro u hu
      rw [uIcc_of_le (by norm_num : (-1:ℝ)≤1)] at hu
      exact along_u ((hS _ ⟨hu,hs⟩).differentiableAt (by simp))
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le (by norm_num : (-1:ℝ)≤1)]
      exact cS.comp (continuous_id.prodMk continuous_const).continuousOn (fun u hu => ⟨hu,hs⟩)

end SphericalLogEnergy.Sector.Stationarity

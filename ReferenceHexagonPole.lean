/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReferenceHexagonMoments

noncomputable section
namespace SphericalLogEnergy.Sector.ReferenceGreen
open Real Triangular Set MeasureTheory Stationarity

private def meanField (p : ParameterRectangle) :=
  width*(regularAt p+tan (angleAt p.1)*conjugateAt p)

private theorem meanField_smooth {p : ParameterRectangle} (hp : p∈rectangle) :
    ContDiffAt ℝ ⊤ meanField p := by
  have ha : ContDiffAt ℝ ⊤ (fun p : ParameterRectangle => tan (angleAt p.1)) p := by
    simp only [tan_eq_sin_div_cos]; unfold angleAt; fun_prop (disch:=exact (bounds hp).2.1.ne')
  exact contDiffAt_const.mul ((regular_smooth hp).add (ha.mul (conjugate_smooth hp)))

private theorem homotopy_eq {p : ParameterRectangle} (hp : p∈rectangle) (hs : p.2 ≠ 0) :
    ds meanField p = (p.2)⁻¹ * du conjugateAt p := by
  have hr := along_s ((regular_smooth hp).differentiableAt (by simp))
  have hi := along_s ((conjugate_smooth hp).differentiableAt (by simp))
  have hh := (along_s ((meanField_smooth hp).differentiableAt (by simp))).unique
    ((hr.add (hi.const_mul (tan (angleAt p.1)))).const_mul width)
  rw [hh,(regular_partials hp).1,(conjugate_partials hp).1,(conjugate_partials hp).2]
  dsimp only [radiusAt]; field_simp [hs] <;> ring

private theorem meanField_bottom (u : ℝ) : meanField (u,0)=width*coreShift := by
  simp [meanField,regularAt,conjugateAt,fieldAt,radiusAt,polarPoint,harmonicField,complexHarmonicTerm]

private theorem top_meanField :
    (∫ u in (-1:ℝ)..1,meanField (u,1))=2*width*coreShift := by
  have cD : ContinuousOn (ds meanField) rectangle := fun p hp =>
    (partial_smooth (meanField_smooth hp) _).continuousAt.continuousWithinAt
  have cV : ContinuousOn (du conjugateAt) rectangle := fun p hp =>
    (partial_smooth (conjugate_smooth hp) _).continuousAt.continuousWithinAt
  have sI {s : ℝ} (hs : s∈Ioo (0:ℝ) 1) : (∫ u in (-1:ℝ)..1, ds meanField (u,s))=0 := by
    have eq : (∫ u in (-1:ℝ)..1, ds meanField (u,s))=s⁻¹*(∫ u in (-1:ℝ)..1,du conjugateAt (u,s)) := by
      rw [←intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le (by norm_num : (-1:ℝ)≤1)] at hu
      exact homotopy_eq (p:=(u,s)) ⟨hu,mem_Icc_of_Ioo hs⟩ hs.1.ne'
    have dv : (∫ u in (-1:ℝ)..1,du conjugateAt (u,s))=conjugateAt (1,s)-conjugateAt (-1,s) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun u => conjugateAt (u,s))
      · intro u hu
        rw [uIcc_of_le (by norm_num : (-1:ℝ)≤1)] at hu
        exact along_u ((conjugate_smooth (p:=(u,s)) ⟨hu,mem_Icc_of_Ioo hs⟩).differentiableAt (by simp))
      · apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le (by norm_num : (-1:ℝ)≤1)]
        exact cV.comp (continuous_id.prodMk continuous_const).continuousOn (fun u hu => ⟨hu,mem_Icc_of_Ioo hs⟩)
    rw [eq,dv,(side_flux (Or.inl rfl) (mem_Icc_of_Ioo hs)).2,(side_flux (Or.inr rfl) (mem_Icc_of_Ioo hs)).2,sub_self,mul_zero]
  have z : rectangleIntegral (ds meanField)=0 := by
    rw [rect_fubini cD]
    refine Eq.trans (intervalIntegral.integral_congr_Ioo_of_le zero_le_one (g:=fun _ => 0) (fun s hs => sI hs)) (by simp)
  have is (u : ℝ) (hu : u∈Icc (-1:ℝ) 1) :
      (∫ s in (0:ℝ)..1,ds meanField (u,s))=meanField (u,1)-width*coreShift := by
    rw [←meanField_bottom u]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun s => meanField (u,s))
    · intro s hs
      rw [uIcc_of_le zero_le_one] at hs
      exact along_s ((meanField_smooth (p:=(u,s)) ⟨hu,hs⟩).differentiableAt (by simp))
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le zero_le_one]
      exact cD.comp (continuous_const.prodMk continuous_id).continuousOn (fun s hs => ⟨hu,hs⟩)
  have ctop : ContinuousOn (fun u : ℝ => meanField (u,1)) (uIcc (-1:ℝ) 1) := by
    rw [uIcc_of_le (by norm_num : (-1:ℝ)≤1)]
    apply (show ContinuousOn meanField rectangle from fun p hp => (meanField_smooth hp).continuousAt.continuousWithinAt).comp
      (continuous_id.prodMk continuous_const).continuousOn
    exact fun u hu => ⟨hu,by constructor <;> norm_num⟩
  have hv : rectangleIntegral (ds meanField)=(∫ u in (-1:ℝ)..1,meanField (u,1)-width*coreShift) :=
    intervalIntegral.integral_congr (fun u hu => is u (by simpa only [uIcc_of_le (by norm_num : (-1:ℝ)≤1)] using hu))
  rw [hv,intervalIntegral.integral_sub ctop.intervalIntegrable intervalIntegrable_const,intervalIntegral.integral_const] at z
  simp only [smul_eq_mul] at z
  linarith

/-- The harmonic mean at the logarithmic pole, with the exact flux on the
sloping polygonal edge. The radial homotopy treats the origin directly. -/
theorem logarithmic_pole_flux :
    (∫ u in (-1:ℝ)..1,width*(regularAt (u,1)-(1-π*(lengthAt u)^2)*log (lengthAt u))) =
      2*width*coreShift := by
  let A := fun u : ℝ => log (lengthAt u)*conjugateAt (u,1)
  let B := fun u : ℝ => width*(regularAt (u,1)-(1-π*(lengthAt u)^2)*log (lengthAt u))
  have diff (u : ℝ) (hu : u∈Icc (-1:ℝ) 1) :
      HasDerivAt A (meanField (u,1)-B u) u := by
    have hp : (u,(1:ℝ))∈rectangle := ⟨hu,by constructor <;> norm_num⟩
    have b := bounds hp
    have hl := (length_deriv b.2.1.ne').log b.2.2.1.ne'
    have hv := along_u ((conjugate_smooth hp).differentiableAt (by simp))
    apply (hl.mul hv).congr_deriv
    rw [top_flux hu]; unfold meanField B
    dsimp only
    field_simp [b.2.2.1.ne'] <;> ring
  have ct : ContinuousOn (fun u => meanField (u,1)) (uIcc (-1:ℝ) 1) := by
    rw [uIcc_of_le (by norm_num : (-1:ℝ)≤1)]
    intro u hu
    have hp : (u,(1:ℝ))∈rectangle := ⟨hu,by constructor <;> norm_num⟩
    exact ((meanField_smooth hp).continuousAt.comp (f:=fun u : ℝ => (u,(1:ℝ))) (continuous_id.prodMk continuous_const).continuousAt).continuousWithinAt
  have cb : ContinuousOn B (uIcc (-1:ℝ) 1) := by
    rw [uIcc_of_le (by norm_num : (-1:ℝ)≤1)]
    intro u hu
    have hp : (u,(1:ℝ))∈rectangle := ⟨hu,by constructor <;> norm_num⟩
    have b := bounds hp
    have hc := (length_deriv b.2.1.ne').continuousAt
    have cr : ContinuousAt (fun u : ℝ => regularAt (u,1)) u := (regular_smooth hp).continuousAt.comp
      (f:=fun u : ℝ => (u,(1:ℝ))) (continuous_id.prodMk continuous_const).continuousAt
    exact (continuousAt_const.mul (cr.sub ((continuousAt_const.sub (continuousAt_const.mul (hc.pow 2))).mul
      (hc.log b.2.2.1.ne')))).continuousWithinAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=A)
    (fun u hu => diff u (by simpa only [uIcc_of_le (by norm_num : (-1:ℝ)≤1)] using hu))
    (ct.sub cb).intervalIntegrable
  have hs : (1:ℝ)∈Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  rw [intervalIntegral.integral_sub ct.intervalIntegrable cb.intervalIntegrable,top_meanField] at h
  simp only [A,(side_flux (Or.inl rfl) hs).2,(side_flux (Or.inr rfl) hs).2,mul_zero,sub_zero] at h
  change (∫ u in (-1:ℝ)..1,B u)=_
  linarith

end SphericalLogEnergy.Sector.ReferenceGreen

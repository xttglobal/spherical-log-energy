/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReferenceStationarityBoundary

noncomputable section
namespace SphericalLogEnergy.Sector.Stationarity
open Real Triangular Set Filter Topology MeasureTheory

private theorem rect_add {F G : ParameterRectangle → ℝ} (h : ContinuousOn F rectangle) (g : ContinuousOn G rectangle) :
    rectangleIntegral (fun p => F p+G p)=rectangleIntegral F+rectangleIntegral G := by
  rw [rect_value (F:=fun p => F p+G p) (h.add g),rect_value h,rect_value g]
  exact integral_add (h.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
    (g.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))

private theorem rect_mul (F : ParameterRectangle → ℝ) (c : ℝ) :
    rectangleIntegral (fun p => c*F p)=c*rectangleIntegral F := by
  simp only [rectangleIntegral,intervalIntegral.integral_const_mul]

private theorem rect_div (F : ParameterRectangle → ℝ) (c : ℝ) :
    rectangleIntegral (fun p => F p/c)=rectangleIntegral F/c := by
  simp only [rectangleIntegral,intervalIntegral.integral_div]

private theorem action_difference (v : Variation) {t : ℝ} (h : regularDomain v t) :
    straightAction (d v t) (m v t) (w v t)-frozenAction v t =
      -(∫ u in (-1:ℝ)..1,facetTerm v (t,u))+
        ((∫ s in (0:ℝ)..1,sideTerm v 1 (t,s))-(∫ s in (0:ℝ)..1,sideTerm v (-1) (t,s)))/π-
        rectangleIntegral (fun p => gapDensity v (t,p))/(2*π) := by
  let D := fun p : ParameterRectangle => frozenDensity v (t,p)
  let C := fun p : ParameterRectangle => crossDensity v (t,p)
  let G := fun p : ParameterRectangle => gapDensity v (t,p)
  let S := fun u => surface v t u
  let T := fun u => gridDefect v t (u,1)*facetStream v t u
  have slice (F : X → ℝ) (g : ∀ p∈rectangle,ContDiffAt ℝ ⊤ F (t,p)) :
      ContinuousOn (fun p => F (t,p)) rectangle := fun p hp =>
    ((g p hp).continuousAt.comp (f:=fun p : ParameterRectangle => (t,p)) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have cD : ContinuousOn D rectangle := slice _ (fun p hp => (density_smooth (h p hp)).2)
  have cC : ContinuousOn C rectangle := slice _ (fun p hp => (stiffness_smooth (h p hp)).1)
  have cG : ContinuousOn G rectangle := slice _ (fun p hp => (stiffness_smooth (h p hp)).2)
  have cS (u : ℝ) (hu : u∈Icc (-1:ℝ) 1) : ContinuousAt S u ∧ ContinuousAt T u := by
    have ⟨a,b,e⟩ := top_data (v:=v) (p:=(t,u)) (h (u,1) ⟨hu,by constructor <;> norm_num⟩)
    have inc : ContinuousAt (fun x : ℝ => (t,x)) u := continuousAt_const.prodMk continuousAt_id
    exact ⟨(b.mul a).continuousAt.comp (f:=fun x : ℝ => (t,x)) inc,
      (a.mul e).continuousAt.comp (f:=fun x : ℝ => (t,x)) inc⟩
  have cSq : ContinuousOn (fun p : ParameterRectangle => S p.1) rectangle :=
    fun p hp => ((cS _ hp.1).1.comp continuousAt_fst).continuousWithinAt
  have sub : rectangleIntegral (fun p => physicalDensity v (t,p))=rectangleIntegral D-
      rectangleIntegral (fun p : ParameterRectangle => S p.1)-(2*rectangleIntegral C+rectangleIntegral G)/(2*π) := by
    rw [rect_congr (fun p hp => density_split v h hp)]
    change rectangleIntegral (fun p => D p-S p.1-(2*C p+G p)/(2*π))=_
    have h₁ : ContinuousOn (fun p : ParameterRectangle => D p-S p.1) rectangle := cD.sub cSq
    have h₂ : ContinuousOn (fun p : ParameterRectangle => (2:ℝ)*C p) rectangle := continuousOn_const.mul cC
    have h₃ : ContinuousOn (fun p : ParameterRectangle => (2*C p+G p)/(2*π)) rectangle := (h₂.add cG).div_const _
    rw [rect_sub h₁ h₃,rect_sub cD cSq,rect_div,rect_add h₂ cG,rect_mul]
  have sEq : rectangleIntegral (fun p : ParameterRectangle => S p.1) = ∫ u in (-1:ℝ)..1,S u := by
    simp only [rectangleIntegral,intervalIntegral.integral_const,sub_zero,one_smul]
  have iS : IntervalIntegrable S volume (-1) 1 := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le (by norm_num)]
    exact fun u hu => (cS u hu).1.continuousWithinAt
  have iT : IntervalIntegrable T volume (-1) 1 := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le (by norm_num)]
    exact fun u hu => (cS u hu).2.continuousWithinAt
  have iR (u : ℝ) (hu : u∈Icc (-1:ℝ) 1) : IntervalIntegrable (fun s => sideTerm v u (t,s)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le (by norm_num)]
    intro s hs
    have ⟨a,b⟩ := side_data (v:=v) (u:=u) (p:=(t,s)) (h (u,s) ⟨hu,hs⟩)
    exact ((a.mul b).continuousAt.comp (f:=fun x : ℝ => (t,x)) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have facet : (∫ u in (-1:ℝ)..1,facetTerm v (t,u))=(∫ u in (-1:ℝ)..1,S u)+(∫ u in (-1:ℝ)..1,T u)/π := by
    rw [←intervalIntegral.integral_div,←intervalIntegral.integral_add iS (iT.div_const π)]
    apply intervalIntegral.integral_congr; intro u _
    change gridDefect v t (u,1)*(weight v (t,u,1)+facetStream v t u/π)=
      weight v (t,u,1)*gridDefect v t (u,1)+gridDefect v t (u,1)*facetStream v t u/π
    ring
  have eb := cross_boundary v h
  change rectangleIntegral C=(∫ u in (-1:ℝ)..1,T u)-
    ∫ s in (0:ℝ)..1,(sideTerm v 1 (t,s)-sideTerm v (-1) (t,s)) at eb
  rw [intervalIntegral.integral_sub (iR 1 (by constructor <;> norm_num)) (iR (-1) (by constructor <;> norm_num))] at eb
  rw [physical_rectangle v h,frozen_rectangle v h,sub,sEq,eb,facet]
  change _ - rectangleIntegral D = _+_ - rectangleIntegral G/(2*π)
  field_simp [pi_ne_zero] <;> ring

theorem fixed_field_reduction (v : Variation) :
    HasDerivAt (fun t => straightAction (d v t) (m v t) (w v t)-frozenAction v t) 0 0 := by
  have ray := ((side_zero v 1 (Or.inl rfl)).sub (side_zero v (-1) (Or.inr rfl))).div_const π
  have der := (((facet_zero v).neg.add ray).sub ((gap_zero v).div_const (2*π)))
  apply (der.congr_deriv (by ring)).congr_of_eventuallyEq
  filter_upwards [good_near v] with t ht
  exact action_difference v ht

end SphericalLogEnergy.Sector.Stationarity

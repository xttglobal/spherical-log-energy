/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReferenceStationarityMovingRay
import ReferenceStationarityDensities

noncomputable section
namespace SphericalLogEnergy.Sector.Stationarity
open Real Triangular Set Filter Topology MeasureTheory

private theorem normalized_integral (F : ℝ → ℝ) (v : Variation) (t : ℝ) :
    (∫ θ in (m v t-w v t)..(m v t+w v t),F θ)=w v t*(∫ u in (-1:ℝ)..1,F (angle v t u)) := by
  simpa only [angle,smul_eq_mul,mul_neg_one,mul_one,←sub_eq_add_neg] using
    (intervalIntegral.smul_integral_comp_add_mul F (a:=(-1:ℝ)) (b:=1) (w v t) (m v t)).symm

theorem frozen_split (v : Variation) :
    (fun t => frozenAction v t) =ᶠ[𝓝 0] fun t =>
      (∫ θ in (m v t-w v t)..(m v t+w v t),referenceRay θ)+
        t*(v.distance*w v t*rectangleIntegral (fun p => force v (t,p))) := by
  filter_upwards [good_near v,moving_ray_domain v] with t dom rays
  let G := fun u => ∫ s in (0:ℝ)..1,force v (t,u,s)
  have g : IntervalIntegrable G volume (-1) 1 := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le (by norm_num)]
    intro u hu
    apply ContinuousAt.continuousWithinAt
    apply (interval_derivative (a:=0) (b:=1) (t:=u) (F:=fun p : ℝ × ℝ => force v (t,p)) (by norm_num) ?_).continuousAt
    intro s hs
    have ⟨lo,hi⟩ := force_bounds dom (rays u hu) hu hs
    have sm := force_smooth (v:=v) (p:=(t,u,s)) (rays u hu).1 lo hi
    exact (sm.comp (u,s) (f:=fun p : ℝ × ℝ => (t,p)) (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)
  have rc : IntervalIntegrable (fun u => referenceRay (angle v t u)) volume (-1) 1 := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le (by norm_num)]
    intro u hu; exact ((referenceRay_cont (rays u hu)).comp (f:=angle v t) (by unfold angle; fun_prop)).continuousWithinAt
  rw [frozenAction,normalized_integral,normalized_integral (F:=referenceRay)]
  have rep : (∫ u in (-1:ℝ)..1,frozenRay (L v t (angle v t u)) (angle v t u)) =
    ∫ u in (-1:ℝ)..1,referenceRay (angle v t u)+t*v.distance*G u := by
    apply intervalIntegral.integral_congr; intro u hu; rw [uIcc_of_le (by norm_num)] at hu
    exact frozen_increment v dom (rays u hu) hu
  rw [rep,intervalIntegral.integral_add rc (g.const_mul _),intervalIntegral.integral_const_mul]
  change _ = _+t*(v.distance*w v t*(∫ u in (-1:ℝ)..1,G u))
  ring

theorem reference_force (v : Variation) :
    w v 0*rectangleIntegral (fun p => force v (0,p)) = clipRadius*edgePressure := by
  let F := fun θ => edgeLoad (inradius*tan θ)*(inradius/cos θ^2)
  have eq : rectangleIntegral (fun p => force v (0,p))=∫ u in (-1:ℝ)..1,F (angle v 0 u) := by
    apply intervalIntegral.integral_congr; intro u hu; rw [uIcc_of_le (by norm_num)] at hu
    have hp : (u,(0:ℝ))∈rectangle := ⟨hu,by constructor <;> norm_num⟩
    have θ := (path_interval v hp).1
    have c := (path_interval v hp).2.1.ne'
    have hh (s : ℝ) : force v (0,u,s)=F (angle v 0 u) := by
      simp only [force,interpolant,path_length_zero,referenceLength,sub_self,mul_zero,add_zero]
      rw [facet_pressure θ]; unfold F sectorLength; ring
    simp only [hh,intervalIntegral.integral_const,sub_zero,one_smul]
  rw [eq,←normalized_integral]; simpa only [m,w,zero_mul,zero_sub,zero_add,add_zero] using integrated_edge_load

private theorem endpoint_deriv (v : Variation) :
    HasDerivAt (fun t => ∫ θ in (m v t-w v t)..(m v t+w v t),referenceRay θ)
      (2*v.width*((diskAction-circularLoss)/(2*π))) 0 := by
  let a : ℝ := -(π/6)
  let b : ℝ := π/6
  have hab : a ≤ b := by dsimp [a,b]; linarith [pi_pos]
  have incl : uIcc a b ⊆ rayDomain := by rw [uIcc_of_le hab]; exact fun _ h => rays_mem h
  have cont : ContinuousOn referenceRay rayDomain := fun _ h => (referenceRay_cont h).continuousWithinAt
  have hint : IntervalIntegrable referenceRay volume a b := (cont.mono incl).intervalIntegrable
  have ma := rays_mem (show a∈Icc a b from ⟨le_rfl,hab⟩)
  have mb := rays_mem (show b∈Icc a b from ⟨hab,le_rfl⟩)
  have der := intervalIntegral.integral_hasFDerivAt hint (ContinuousOn.stronglyMeasurableAtFilter rayDomain_open cont a ma)
    (ContinuousOn.stronglyMeasurableAtFilter rayDomain_open cont b mb) (referenceRay_cont ma) (referenceRay_cont mb)
  have dm : HasDerivAt (m v) v.midpoint 0 := by
    change HasDerivAt (fun x : ℝ => x*v.midpoint) v.midpoint 0
    simpa only [id_eq,one_mul] using (hasDerivAt_id (0:ℝ)).mul_const v.midpoint
  have dw : HasDerivAt (w v) v.width 0 := by
    change HasDerivAt (fun x : ℝ => π/6+x*v.width) v.width 0
    simpa only [id_eq,one_mul] using (((hasDerivAt_id (0:ℝ)).mul_const v.width).const_add (π/6))
  have dEnds := (dm.sub dw).prodMk (dm.add dw)
  have D : (m v 0-w v 0,m v 0+w v 0)=(a,b) := by simp [a,b,m,w]
  rw [←D] at der
  apply (der.comp_hasDerivAt 0 dEnds).congr_deriv
  change (v.midpoint+v.width)*referenceRay b-(v.midpoint-v.width)*referenceRay a=_
  dsimp only [referenceRay,referenceLength,a,b]
  rw [endpoint_ray (Or.inl rfl),endpoint_ray (Or.inr rfl)]
  ring

theorem frozen_deriv (v : Variation) :
    HasDerivAt (frozenAction v) (2*v.width*((diskAction-circularLoss)/(2*π))+v.distance*(clipRadius*edgePressure)) 0 := by
  have h (p : ParameterRectangle) (hp : p∈rectangle) : ContDiffAt ℝ 1 (force v) (0,p) := by
    have ray := rays_mem (path_interval v hp).1
    have ⟨lo,hi⟩ := force_bounds (t:=0) (fun _ h => path_valid v h) ray hp.1 hp.2
    exact (force_smooth (v:=v) (p:=(0,p)) ray.1 lo hi).of_le (by simp)
  have df := rectangle_derivative h
  have dw : HasDerivAt (w v) v.width 0 := by
    change HasDerivAt (fun x : ℝ => π/6+x*v.width) v.width 0
    simpa only [id_eq,one_mul] using (((hasDerivAt_id (0:ℝ)).mul_const v.width).const_add (π/6))
  have dr := (hasDerivAt_id (0:ℝ)).mul ((dw.const_mul v.distance).mul df)
  apply (((endpoint_deriv v).add dr).congr_deriv ?_).congr_of_eventuallyEq (frozen_split v)
  simp only [Pi.mul_apply,id_eq,zero_mul,add_zero,one_mul]
  rw [←reference_force v]; ring

end SphericalLogEnergy.Sector.Stationarity

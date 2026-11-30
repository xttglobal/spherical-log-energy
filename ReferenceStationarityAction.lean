/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReferenceStationarityDensities

noncomputable section
namespace SphericalLogEnergy.Sector.Stationarity
open Real Triangular Set Filter Topology MeasureTheory

private theorem unit_ray (F : ℝ → ℝ) (l : ℝ) :
    (∫ r in 0..l,F r)=∫ s in (0:ℝ)..1,l*F (s*l) := by
  have h := intervalIntegral.smul_integral_comp_mul_right (a:=(0:ℝ)) (b:=1) F l
  simpa only [zero_mul,one_mul,smul_eq_mul,intervalIntegral.integral_const_mul] using h.symm

private theorem distribute (a b w : ℝ) (F : ℝ → ℝ) (c : IntervalIntegrable F volume 0 1) :
    w*(a-b-(∫ s in (0:ℝ)..1,F s)/(2*π))=
      ∫ s in (0:ℝ)..1,w*a-w*b-w*F s/(2*π) := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const ((c.const_mul w).div_const _),
    intervalIntegral.integral_const,intervalIntegral.integral_div,intervalIntegral.integral_const_mul]
  simp only [sub_zero,one_smul]; ring

private theorem radial_integrable {v : Variation} {t u : ℝ} (dom : regularDomain v t)
    (hu : u ∈ Icc (-1:ℝ) 1) (K : X → ℝ)
    (ck : ∀ p∈rectangle,ContDiffAt ℝ ⊤ K (t,p)) :
    IntervalIntegrable (fun s => rayLength v (t,u,s)*(spatial v (t,u,s)).2.1*K (t,u,s)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le (by norm_num)]
  intro s hs
  have h := dom (u,s) ⟨hu,hs⟩
  have path := path_spatial_smooth v (p:=(t,u,s)) h.2.1
  have r := (continuous_fst.comp continuous_snd).continuousAt.comp path.continuousAt
  have e : ContinuousAt (fun s : ℝ => (t,u,s)) s := by fun_prop
  exact ((((length_smooth h).continuousAt.mul r).mul (ck _ ⟨hu,hs⟩).continuousAt).comp (f:=fun x : ℝ => (t,u,x)) e).continuousWithinAt

theorem physical_rectangle (v : Variation) {t : ℝ} (dom : regularDomain v t) :
    straightAction (d v t) (m v t) (w v t)=rectangleIntegral (fun p => physicalDensity v (t,p)) := by
  rw [normalized_straight_action,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr; intro u hu; rw [uIcc_of_le (by norm_num)] at hu
  let θ := angle v t u
  let l := L v t θ
  let F := fun s => l*(s*l)*kinetic v (t,u,s)
  have ci : IntervalIntegrable F volume 0 1 := radial_integrable dom hu (kinetic v) (fun p hp => (kinetic_smooth (dom p hp)).1)
  have int : sectorDirichlet (d v t) (m v t) (w v t) θ = ∫ s in (0:ℝ)..1,F s := by
    rw [sectorDirichlet,unit_ray]
    apply intervalIntegral.integral_congr; intro s hs; rw [uIcc_of_le (by norm_num)] at hs
    have h := dom (u,s) ⟨hu,hs⟩
    have der := regular_derivs (v:=v) (t:=t) (r:=s*l) (θ:=θ) h
    change l*((deriv (fun a => trialRegular (d v t) (m v t) (w v t) a θ) (s*l)^2 +
      deriv (fun b => trialRegular (d v t) (m v t) (w v t) (s*l) b) θ^2/(s*l)^2)*(s*l)) = l*(s*l)*kinetic v (t,u,s)
    rw [der.1,der.2]
    by_cases hn : s*l=0
    · simp only [hn,mul_zero,zero_mul]
    · unfold kinetic; change _=l*(s*l)*(radial v (t,s*l,θ)^2+angular v (t,s*l,θ)^2)
      obtain ⟨sn,ln⟩ := mul_ne_zero_iff.mp hn
      field_simp [sn,ln] <;> ring
  change w v t*(primitive l-edgeTrace l*(l^2-1/π)-sectorDirichlet (d v t) (m v t) (w v t) θ/(2*π))=_
  rw [int,distribute _ _ _ F ci]
  apply intervalIntegral.integral_congr; intro s _
  dsimp only [physicalDensity,weight,jac,rayLength,F,spatial,radius,l,θ]; ring

theorem frozen_rectangle (v : Variation) {t : ℝ} (dom : regularDomain v t) :
    frozenAction v t=rectangleIntegral (fun p => frozenDensity v (t,p)) := by
  have scale := intervalIntegral.smul_integral_comp_add_mul (fun θ => frozenRay (L v t θ) θ) (a:=(-1:ℝ)) (b:=1) (w v t) (m v t)
  simp only [smul_eq_mul,mul_neg_one,mul_one,←sub_eq_add_neg] at scale
  rw [frozenAction,←scale,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr; intro u hu; rw [uIcc_of_le (by norm_num)] at hu
  let θ := angle v t u
  let l := L v t θ
  let F := fun s => l*(s*l)*frozenKinetic v (t,u,s)
  have ci : IntervalIntegrable F volume 0 1 := radial_integrable dom hu (frozenKinetic v) (fun p hp => (kinetic_smooth (dom p hp)).2)
  have int : energy l θ = ∫ s in (0:ℝ)..1,F s := by
    rw [energy,unit_ray]; apply intervalIntegral.integral_congr; intro s _
    change l*(speedSq (s*l) θ*(s*l))=l*(s*l)*speedSq (s*l) θ; ring
  change w v t*(primitive l-potential l θ*(l^2-1/π)-energy l θ/(2*π))=_
  rw [int,distribute _ _ _ F ci]
  apply intervalIntegral.integral_congr; intro s _
  dsimp only [frozenDensity,weight,jac,rayLength,F,spatial,radius,l,θ]; ring

end SphericalLogEnergy.Sector.Stationarity

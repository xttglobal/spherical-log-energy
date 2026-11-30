/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhysicalTrialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Set MeasureTheory

def physicalRayAction (d m w θ : ℝ) :=
  let L := sectorLength d θ
  π*L^4/8-L^2/2+log L/(2*π)-edgeTrace L*(L^2-1/π)-sectorDirichlet d m w θ/(2*π)

def physicalMarginDensity (d m w u : ℝ) :=
  let θ := m+w*u
  physicalRayAction d m w θ-edgePressure*((sectorLength d θ)^2/2)-angleCoefficient

theorem normalized_straight_action (d m w : ℝ) :
    straightAction d m w=w*(∫ u in (-1:ℝ)..1,physicalRayAction d m w (m+w*u)) := by
  simpa only [straightAction,physicalRayAction,smul_eq_mul,mul_neg_one,mul_one,←sub_eq_add_neg] using
    (intervalIntegral.smul_integral_comp_add_mul (physicalRayAction d m w) (a:=(-1:ℝ)) (b:=1) w m).symm

theorem area_integrand_integrable_of_cos {d m w : ℝ} (hcos : ∀ u∈Icc (-1:ℝ) 1,0<cos (m+w*u)) :
    IntervalIntegrable (fun u => (sectorLength d (m+w*u))^2/2) volume (-1:ℝ) 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (by norm_num)]
  intro u hu
  have hθ : ContinuousAt (fun t : ℝ => cos (m+w*t)) u := by fun_prop
  exact ((((continuousAt_const.div hθ (hcos u hu).ne').pow 2).div_const 2).continuousWithinAt)

theorem area_integrand_integrable {d m w : ℝ} (ha : Admissible d m w) :
    IntervalIntegrable (fun u => (sectorLength d (m+w*u))^2/2) volume (-1:ℝ) 1 :=
  area_integrand_integrable_of_cos (fun _ hu => (ha.radial_length_bounds hu).1)

theorem normalized_flat_area_of_cos {d m w : ℝ} (hcos : ∀ θ∈uIcc (m-w) (m+w),0<cos θ) :
    flatArea d m w=w*(∫ u in (-1:ℝ)..1,(sectorLength d (m+w*u))^2/2) := by
  let f (θ : ℝ) := (sectorLength d θ)^2/2
  change flatArea d m w=w*(∫ u in (-1:ℝ)..1,f (m+w*u))
  rw [←smul_eq_mul (a:=w),intervalIntegral.smul_integral_comp_add_mul f w m]
  dsimp only [f]
  simp only [mul_neg_one,mul_one,←sub_eq_add_neg]
  let I := uIcc (m-w) (m+w)
  have hint : IntervalIntegrable (fun θ => (sectorLength d θ)^2/2) volume (m-w) (m+w) := by
    apply ContinuousOn.intervalIntegrable
    intro θ ht
    exact (((continuousAt_const.div continuous_cos.continuousAt (hcos θ ht).ne').pow 2).div_const 2).continuousWithinAt
  have hd (θ : ℝ) (ht : θ∈I) :
      HasDerivAt (fun t => d^2*tan t/2) ((sectorLength d θ)^2/2) θ := by
    apply (((hasDerivAt_tan (hcos θ ht).ne').const_mul (d^2)).div_const 2).congr_deriv
    unfold sectorLength; rw [div_pow]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  unfold flatArea; ring

theorem normalized_flat_area {d m w : ℝ} (ha : Admissible d m w) :
    flatArea d m w=w*(∫ u in (-1:ℝ)..1,(sectorLength d (m+w*u))^2/2) := by
  apply normalized_flat_area_of_cos
  rw [uIcc_of_le (by linarith [ha.width])]
  exact fun _ ht => (sectorLength_bounds ha ht).1

theorem normalized_exact_margin_of_cos {d m w : ℝ}
    (hcos : ∀ θ∈uIcc (m-w) (m+w),0<cos θ)
    (hc : ∀ u∈Icc (-1:ℝ) 1,0<cos (m+w*u))
    (hi : IntervalIntegrable (fun u => physicalRayAction d m w (m+w*u)) volume (-1:ℝ) 1) :
    exactMargin d m w = w*(∫ u in (-1:ℝ)..1, physicalMarginDensity d m w u)-facetCoefficient := by
  have hp := (area_integrand_integrable_of_cos (d:=d) hc).const_mul edgePressure
  rw [exactMargin,normalized_straight_action,normalized_flat_area_of_cos hcos]
  simp only [physicalMarginDensity]
  rw [intervalIntegral.integral_sub (hi.sub hp) intervalIntegrable_const,
    intervalIntegral.integral_sub hi hp,intervalIntegral.integral_const_mul,intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

theorem normalized_exact_margin {d m w : ℝ} (ha : Admissible d m w)
    (hi : IntervalIntegrable (fun u => physicalRayAction d m w (m+w*u)) volume (-1:ℝ) 1) :
    exactMargin d m w = w*(∫ u in (-1:ℝ)..1, physicalMarginDensity d m w u)-facetCoefficient := by
  apply normalized_exact_margin_of_cos _ (fun _ hu => (ha.radial_length_bounds hu).1) hi
  rw [uIcc_of_le (by linarith [ha.width])]
  exact fun _ ht => (sectorLength_bounds ha ht).1

/-- Changing radial units absorbs both powers of the positive ray length. -/
theorem sectorDirichlet_unit_ray (d m w θ : ℝ) (hL : 0<sectorLength d θ) :
    let L := sectorLength d θ
    let R (r : ℝ) := deriv (fun t => trialRegular d m w t θ) r
    let A (r : ℝ) := deriv (fun t => trialRegular d m w r t) θ
    sectorDirichlet d m w θ = ∫ x in (0:ℝ)..1,((L*R (L*x))^2+(A (L*x)/x)^2)*x := by
  let L := sectorLength d θ
  let R (r : ℝ) := deriv (fun t => trialRegular d m w t θ) r
  let A (r : ℝ) := deriv (fun t => trialRegular d m w r t) θ
  let g (r : ℝ) := (R r^2+A r^2/r^2)*r
  have h := intervalIntegral.smul_integral_comp_mul_left (a:=(0:ℝ)) (b:=1) g L
  rw [mul_zero,mul_one,smul_eq_mul,←intervalIntegral.integral_const_mul] at h
  dsimp only
  calc
    sectorDirichlet d m w θ = ∫ x in (0:ℝ)..1, L*g (L*x) := h.symm
    _ = _ := by
      apply intervalIntegral.integral_congr; intro x _
      change L*g (L*x)=((L*R (L*x))^2+(A (L*x)/x)^2)*x
      by_cases hx : x=0
      · simp [hx,g]
      · have hn : L≠0 := hL.ne'
        unfold g; field_simp [hn,hx] <;> ring

end SphericalLogEnergy.Sector

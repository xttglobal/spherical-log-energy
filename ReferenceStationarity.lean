/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReferenceStationarityDifference
import ReferenceStationarityFrozen

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Triangular
namespace Stationarity

theorem area_deriv (v : Variation) :
    HasDerivAt (fun t => flatArea (d v t) (m v t) (w v t))
      (v.distance*clipRadius+v.width*clipRadius^2) 0 := by
  have dd : HasDerivAt (d v) v.distance 0 := by
    change HasDerivAt (fun t : ℝ => inradius+t*v.distance) v.distance 0
    simpa only [id_eq,one_mul] using (((hasDerivAt_id (0:ℝ)).mul_const v.distance).const_add inradius)
  have dm : HasDerivAt (m v) v.midpoint 0 := by
    change HasDerivAt (fun t : ℝ => t*v.midpoint) v.midpoint 0
    simpa only [id_eq,one_mul] using (hasDerivAt_id (0:ℝ)).mul_const v.midpoint
  have dw : HasDerivAt (w v) v.width 0 := by
    change HasDerivAt (fun t : ℝ => π/6+t*v.width) v.width 0
    simpa only [id_eq,one_mul] using (((hasDerivAt_id (0:ℝ)).mul_const v.width).const_add (π/6))
  have c : cos (π/6) ≠ 0 := by rw [cos_pi_div_six]; positivity
  have cp : cos (m v 0+w v 0)≠0 := by simpa [m,w] using c
  have cm : cos (m v 0-w v 0)≠0 := by simpa [m,w,cos_neg] using c
  have up := (hasDerivAt_tan cp).comp 0 (dm.add dw)
  have dn := (hasDerivAt_tan cm).comp 0 (dm.sub dw)
  apply (((dd.pow 2).mul (up.sub dn)).div_const 2).congr_deriv
  simp only [d,m,w,Pi.add_apply,Pi.sub_apply,zero_mul,zero_add,add_zero,zero_sub,cos_neg,tan_neg,
    Function.comp_apply,Pi.pow_apply]
  rw [←reference_facet_distance,tan_eq_sin_div_cos,sin_pi_div_six]
  field_simp [c] <;> ring

end Stationarity

/-- The first variation of the physical straight-sector margin at the regular
hexagon vanishes in every direction of distance, midpoint and half-width. -/
theorem reference_exact_margin_stationary (x y z : ℝ) :
    HasDerivAt (fun t : ℝ => exactMargin (inradius+t*x) (t*y) (π/6+t*z)) 0 0 := by
  let v : Stationarity.Variation := ⟨x,y,z⟩
  have f := Stationarity.frozen_deriv v
  have h := (Stationarity.fixed_field_reduction v).add f
  have action : HasDerivAt (fun t => straightAction (Stationarity.d v t) (Stationarity.m v t) (Stationarity.w v t))
      (2*z*((diskAction-circularLoss)/(2*π))+x*(clipRadius*edgePressure)) 0 := by
    simpa only [Pi.add_def,sub_add_cancel,zero_add,v] using h
  have dw : HasDerivAt (Stationarity.w v) z 0 := by
    change HasDerivAt (fun t : ℝ => π/6+t*z) z 0
    simpa only [id_eq,one_mul] using (((hasDerivAt_id (0:ℝ)).mul_const z).const_add (π/6))
  have res := (((action.sub ((Stationarity.area_deriv v).const_mul edgePressure)).sub
    (dw.const_mul (2*angleCoefficient))).sub_const facetCoefficient)
  apply res.congr_deriv
  dsimp only [v,angleCoefficient]; ring

end SphericalLogEnergy.Sector

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReferenceHexagonReduction
import ReferenceHexagonPole

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Set Triangular MeasureTheory Stationarity ReferenceGreen

/-- The regular hexagon attains the triangular lattice reference value with
the physical Jacobi potential, the true Dirichlet term, and the finite part
at the pole. -/
theorem reference_straight_action : straightAction inradius 0 (π/6)=etaConstant/6 := by
  let base := fun u => width*topBase u
  let mass := fun u => width*topMass u
  let energy := fun u => topReg u*(width*(1-π*(lengthAt u)^2))
  let first := fun u => (lengthAt u^2/2)*(width*(1-π*(lengthAt u)^2))
  let pole := fun u => width*(topReg u-(1-π*(lengthAt u)^2)*log (lengthAt u))
  let area := fun u => width*(lengthAt u)^2/2
  let I := fun (f : ℝ → ℝ) => ∫ u in (-1:ℝ)..1,f u
  have act : straightAction inradius 0 (π/6)=I base-I energy/(2*π) := by
    rw [action_reduction,show rectangleIntegral bulkEnergy=I energy from regular_energy]
  have m : I mass-I first/2=0 := by
    have h := mass_reduction
    have e : rectangleIntegral bulkFirst=I first := calc
      _ = ∫ u in (-1:ℝ)..1,radialMoment (u,1)*(width*(1-π*lengthAt u^2)) := radial_first_moment
      _ = I first := by simp only [I,first,radialMoment,radiusAt,one_mul]
    rw [e] at h
    exact h
  have pl : I pole=2*width*coreShift := logarithmic_pole_flux
  have ar : I area=1/6 := by
    have h := (normalized_flat_area hexagon_reference_admissible).symm.trans reference_sector_area
    rw [←intervalIntegral.integral_const_mul] at h
    refine Eq.trans (intervalIntegral.integral_congr ?_) h
    intro u _
    simp only [area,lengthAt,angleAt,width,zero_add]; ring
  have ei : IntervalIntegrable energy volume (-1:ℝ) 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (-1:ℝ)≤1)]
    intro u hu
    exact ((topReg_cont hu).mul (continuousAt_const.mul (continuousAt_const.sub (continuousAt_const.mul ((length_cont hu).pow 2))))).continuousWithinAt
  have fi : IntervalIntegrable first volume (-1:ℝ) 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (-1:ℝ)≤1)]
    intro u hu
    have c := (length_cont hu).pow 2
    exact ((c.div_const 2).mul (continuousAt_const.mul (continuousAt_const.sub (continuousAt_const.mul c)))).continuousWithinAt
  have ai : IntervalIntegrable area volume (-1:ℝ) 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (-1:ℝ)≤1)]
    intro u hu
    exact ((continuousAt_const.mul ((length_cont hu).pow 2)).div_const 2).continuousWithinAt
  have pi' : IntervalIntegrable pole volume (-1:ℝ) 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (-1:ℝ)≤1)]
    intro u hu
    have h : (u,(1:ℝ))∈rectangle := ⟨hu,by constructor <;> norm_num⟩
    have c := length_cont hu
    exact (continuousAt_const.mul ((topReg_cont hu).sub ((continuousAt_const.sub (continuousAt_const.mul (c.pow 2))).mul
      (c.log (bounds h).2.2.1.ne')))).continuousWithinAt
  have a₀ : IntervalIntegrable base volume (-1:ℝ) 1 := base_mass_integrable.1
  have m₀ : IntervalIntegrable mass volume (-1:ℝ) 1 := base_mass_integrable.2
  have pointwise (u : ℝ) : (base u-energy u/(2*π))+(mass u-first u/2)=pole u/(2*π)+vertexValue*area u := by
    dsimp [base,mass,first,energy,pole,area,topBase,topMass,polePrimitive,singularRadial]
    field_simp [pi_ne_zero]; ring
  have integrated : (∫ u in (-1:ℝ)..1,(base u-energy u/(2*π))+(mass u-first u/2)) =
      (∫ u in (-1:ℝ)..1,pole u/(2*π)+vertexValue*area u) :=
    intervalIntegral.integral_congr (fun u _ => pointwise u)
  rw [intervalIntegral.integral_add (a₀.sub (ei.div_const _)) (m₀.sub (fi.div_const _)),
    intervalIntegral.integral_sub a₀ (ei.div_const _),intervalIntegral.integral_sub m₀ (fi.div_const _),
    intervalIntegral.integral_add (pi'.div_const _) (ai.const_mul vertexValue),
    intervalIntegral.integral_const_mul vertexValue area,intervalIntegral.integral_div,intervalIntegral.integral_div,
    intervalIntegral.integral_div] at integrated
  change (I base-I energy/(2*π))+(I mass-I first/2)=I pole/(2*π)+vertexValue*I area at integrated
  rw [←act,m,pl,ar,add_zero] at integrated
  rw [integrated,coreShift,width]; field_simp [pi_ne_zero]; ring

/-- Exact saturation of the calibrated single-facet margin at the regular
physical hexagon. -/
theorem reference_exact_margin : exactMargin inradius 0 (π/6)=0 := by
  rw [exactMargin,reference_straight_action,reference_sector_area]
  linarith only [reference_calibration]

end SphericalLogEnergy.Sector

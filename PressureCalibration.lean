/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PressureProducts
import CalibratedCoefficients
import SectorInputs

noncomputable section
namespace SphericalLogEnergy.Sector
open Finset Real

local instance : Inhabited RationalBall := ⟨⟨0,0⟩⟩
set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def pBall := RationalBall.between piLo piHi
private def sBall := RationalBall.between sqrt3Lo sqrt3Hi
private def invBall := RationalBall.between (1/piHi) (1/piLo)
private def angleBall := (pBall.mul sBall).mul (.point (1/18))
private def cBall := pBall.mul halfEdgeSqBall

private theorem inv_mem : invBall.mem (1/π) := by
  apply RationalBall.between_mem
  push_cast
  exact ⟨one_div_le_one_div_of_le pi_pos pi_interval.2,one_div_le_one_div_of_le (by norm_num [piLo]) pi_interval.1⟩

private theorem angle_mem : angleBall.mem (π/(6*sqrt 3)) := by
  have h := RationalBall.mul_mem (RationalBall.mul_mem (RationalBall.between_mem pi_interval)
    (RationalBall.between_mem sqrt3_interval)) (RationalBall.point_mem (1/18))
  change angleBall.mem _ at h
  convert h using 1
  push_cast
  field_simp [show sqrt 3≠0 by positivity]
  nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤3)]

private theorem c_mem : cBall.mem (π*halfEdge^2) :=
  RationalBall.mul_mem (RationalBall.between_mem pi_interval) halfEdgeSqBall_mem

private def weightedTable (g : ℕ → RationalBall) := RationalBall.sum (range 12)
  (fun i => pressureScales[i]!.mul (g i))

private theorem weightedTable_mem {g : ℕ → RationalBall} {f : ℕ → ℝ}
    (h : ∀ i, i<12 → (g i).mem (f i)) :
    (weightedTable g).mem (∑ i ∈ range 12,modeScale i*f i) :=
  RationalBall.sum_mem (fun i hi => RationalBall.mul_mem (pressureScale_mem (mem_range.mp hi)) (h i (mem_range.mp hi)))

private def meanBall := weightedTable (fun i => .point meanMoments[i]!)
private def linearBall := weightedTable (fun i => .point linearMoments[i]!)
private def ratBall := weightedTable (fun i =>
  (RationalBall.point rationalConstant[i]!).add ((RationalBall.point rationalAngle[i]!).mul angleBall))
private def quadBall := RationalBall.sum (range 12) fun i => RationalBall.sum (range 12)
  fun j => (pressureScales[i]!.mul pressureScales[j]!).mul (.point (crossMoments[i]!)[j]!)

private theorem mean_mem : meanBall.mem meanModeSum := by
  apply weightedTable_mem
  intro k hk
  have he := (checkedMoments ⟨k,hk⟩).1
  rw [show meanMoments[k]! = _ from he]
  simpa only [Rat.cast_sub] using RationalBall.point_mem (modeMean (3*(k+1))-endpointMode (3*(k+1)))

private theorem linear_mem : linearBall.mem linearModeSum := by
  apply weightedTable_mem
  intro k hk
  rw [show linearMoments[k]! = _ from (checkedMoments ⟨k,hk⟩).2.1]
  exact RationalBall.point_mem _

private theorem rat_mem : ratBall.mem rationalModeSum := by
  apply weightedTable_mem
  intro k hk
  have h := (checkedMoments ⟨k,hk⟩).2.2
  rw [show rationalConstant[k]! = _ from h.1,show rationalAngle[k]! = _ from h.2]
  exact RationalBall.add_mem (RationalBall.point_mem _) (RationalBall.mul_mem (RationalBall.point_mem _) angle_mem)

private theorem quad_mem : quadBall.mem quadraticModeSum := by
  apply RationalBall.sum_mem
  intro i hi
  apply RationalBall.sum_mem
  intro j hj
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  rw [show (crossMoments[i]!)[j]! = _ from checkedCross ⟨i,hi'⟩ ⟨j,hj'⟩]
  exact RationalBall.mul_mem (RationalBall.mul_mem (pressureScale_mem hi') (pressureScale_mem hj')) (RationalBall.point_mem _)

private def squareBall :=
  ((((((angleBall.mul (.point (1/2))).add (.point (-1/8))).add
    ((cBall.pow 2).mul (.point (1/3)))).add (((.point 2 : RationalBall).mul cBall).mul linearBall)).add quadBall).add
    (((.point (-2) : RationalBall).mul cBall).mul ((RationalBall.point 1).add ((RationalBall.point (-3)).mul angleBall)))).add
    ((RationalBall.point (-2)).mul ratBall)

private theorem square_mem : squareBall.mem scaledSquareAverage := by
  have h₀ := RationalBall.add_mem (RationalBall.mul_mem angle_mem (RationalBall.point_mem (1/2))) (RationalBall.point_mem (-1/8))
  have h₁ := RationalBall.add_mem h₀ (RationalBall.mul_mem (RationalBall.pow_mem c_mem 2) (RationalBall.point_mem (1/3)))
  have h₂ := RationalBall.add_mem (RationalBall.add_mem h₁ (RationalBall.mul_mem (RationalBall.mul_mem (RationalBall.point_mem 2) c_mem) linear_mem)) quad_mem
  have h₃ := RationalBall.add_mem (RationalBall.point_mem 1) (RationalBall.mul_mem (RationalBall.point_mem (-3)) angle_mem)
  have hh := RationalBall.add_mem (RationalBall.add_mem h₂ (RationalBall.mul_mem (RationalBall.mul_mem (RationalBall.point_mem (-2)) c_mem) h₃))
    (RationalBall.mul_mem (RationalBall.point_mem (-2)) rat_mem)
  change squareBall.mem _ at hh
  convert hh using 1
  unfold scaledSquareAverage; push_cast; ring

private def massBall := (((RationalBall.point 1).add ((sBall.mul pBall).mul (.point (-1/6)))).add
    (cBall.mul (.point (-1/3)))).add meanBall

private theorem mass_mem : massBall.mem (1-sqrt 3*π/6-π*halfEdge^2/3+meanModeSum) := by
  have h := RationalBall.mul_mem (RationalBall.between_mem sqrt3_interval) (RationalBall.between_mem pi_interval)
  have hh := RationalBall.add_mem (RationalBall.add_mem (RationalBall.add_mem (RationalBall.point_mem 1)
    (RationalBall.mul_mem h (RationalBall.point_mem (-1/6)))) (RationalBall.mul_mem c_mem (RationalBall.point_mem (-1/3)))) mean_mem
  change massBall.mem _ at hh
  convert hh using 1
  push_cast; ring

private def inverseScale := ((RationalBall.point 3).mul sBall).mul invBall
private theorem inverseScale_mem : inverseScale.mem (1/(2*π*halfEdge^2)) := by
  have h := RationalBall.mul_mem (RationalBall.mul_mem (RationalBall.point_mem 3) (RationalBall.between_mem sqrt3_interval)) inv_mem
  change inverseScale.mem _ at h
  convert h using 1
  rw [halfEdge,div_pow,clipRadius_sq,radiusSq]
  push_cast
  field_simp

private def finiteBall := ((RationalBall.point (-2)).mul massBall).add (squareBall.mul inverseScale).neg

private theorem finite_mem : finiteBall.mem finitePressure := by
  have h := RationalBall.add_mem (RationalBall.mul_mem (RationalBall.point_mem (-2)) mass_mem)
    (RationalBall.neg_mem (RationalBall.mul_mem square_mem inverseScale_mem))
  change finiteBall.mem _ at h
  convert h using 1
  rw [finitePressure_formula]; push_cast; ring

/-- The dimensional pressure of the actual primitive triangular cell satisfies the exact two
dyadic endpoints used as physical inputs in every sector circuit. -/
theorem edgePressure_enclosed : Archive.alphaBounds.contains edgePressure := by
  have he : (⟨0,3/10^17⟩:RationalBall).mem (edgePressure-finitePressure) := by
    simpa only [RationalBall.mem,Rat.cast_zero,sub_zero,Rat.cast_div,Rat.cast_ofNat,Rat.cast_pow] using finitePressure_error
  have h := RationalBall.add_mem finite_mem he
  have hh := RationalBall.enclosed (b:=Archive.alphaBounds) h (by decide +kernel) (by decide +kernel)
  simpa only [add_sub_cancel_left,add_sub_cancel] using hh

theorem physicalCalibrationEnclosures : CalibrationEnclosures :=
  ⟨edgePressure_enclosed,(calibrated_coefficients edgePressure_enclosed).1,
    (calibrated_coefficients edgePressure_enclosed).2,coreShift_enclosed⟩

end SphericalLogEnergy.Sector

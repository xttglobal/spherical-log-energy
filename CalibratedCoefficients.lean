/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CircularLoss
import ReferenceEnclosure

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Finset Triangular

local instance : Inhabited RationalBall := ⟨⟨0,0⟩⟩

private def weights : Array RationalBall := #[
  ⟨(-217149321978718548745994617952)/10^30,75968896252193/10^30⟩,
  ⟨(8243676230037969416183215794)/10^30,2165958651916/10^30⟩,
  ⟨(-304817271572957631939207613)/10^30,92630874872/10^30⟩,
  ⟨(11290080455929781145936156)/10^30,3521347199/10^30⟩,
  ⟨(-418150287505210869578421)/10^30,125496962/10^30⟩,
  ⟨(15487048790479344252507)/10^30,4293674/10^30⟩,
  ⟨(-573594398103783538963)/10^30,142823/10^30⟩,
  ⟨(21244236968908190455)/10^30,9310/10^30⟩,
  ⟨(-786823591438152239)/10^30,301/10^30⟩,
  ⟨(29141614497713307)/10^30,12/10^30⟩,
  ⟨(-1079319055470857)/10^30,3/10^30⟩,
  ⟨(39974779832254)/10^30,3/10^30⟩]

private theorem weight_check : ∀ k : Fin 12,
    let b := weights[k.val]!
    let a := (RationalBall.point (6*(k.val+1):ℕ)).mul (vertexTermBall k.val)
    |a.center-b.center|+a.error ≤ b.error := by decide +kernel

private theorem weight_mem {k : ℕ} (hk : k<12) : weights[k]!.mem (weightedVertexMode k) := by
  have h := RationalBall.mul_mem (RationalBall.point_mem (6*(k+1):ℕ)) (vertexTermBall_mem hk)
  have hh := RationalBall.weaken h (weight_check ⟨k,hk⟩)
  convert hh using 1
  unfold weightedVertexMode
  push_cast
  ring

private def finiteLossInterval := (⟨3738613561952507127330158750/10^30,4/10^18⟩ : RationalBall)

private theorem finiteLossInterval_mem : finiteLossInterval.mem finiteCircularLoss := by
  let pair (i j : ℕ) := (weights[i]!.mul weights[j]!).mul (.point (1/(6*(i+j+2):ℕ)))
  have hp {i j : ℕ} (hi : i<12) (hj : j<12) : (pair i j).mem
      (weightedVertexMode i*weightedVertexMode j/((6*(i+1):ℕ)+(6*(j+1):ℕ):ℝ)) := by
    have h := RationalBall.mul_mem (RationalBall.mul_mem (weight_mem hi) (weight_mem hj))
      (RationalBall.point_mem (1/(6*(i+j+2):ℕ)))
    change (pair i j).mem _ at h
    convert h using 1
    push_cast
    ring_nf
  have h := RationalBall.sum_mem (s:=range 12) (fun i hi => RationalBall.sum_mem (s:=range 12)
    (fun j hj => hp (mem_range.mp hi) (mem_range.mp hj)))
  rw [finiteCircularLoss_eq]
  exact RationalBall.weaken h (by decide +kernel)

def circularLossBall : RationalBall := ⟨3738613561952507127330158750/10^30,24/10^18⟩

theorem circularLossBall_mem : circularLossBall.mem circularLoss := by
  have he : (⟨0,2/10^17⟩:RationalBall).mem (circularLoss-finiteCircularLoss) := by
    simpa [RationalBall.mem] using circularLoss_error
  have h := RationalBall.weaken (b:=circularLossBall) (RationalBall.add_mem finiteLossInterval_mem he)
    (by decide +kernel)
  simpa only [add_sub_cancel_left,add_sub_cancel] using h

private def piBall := RationalBall.between piLo piHi
private def inversePiBall := RationalBall.between (1/piHi) (1/piLo)
private def diskBall := (logRadiusBall.add (piBall.mul radiusSquaredBall).neg).add
  (((piBall.mul radiusSquaredBall).pow 2).mul (.point (1/4)))
private def pressureBall := RationalBall.between Archive.alphaBounds.lo Archive.alphaBounds.hi

private theorem diskBall_mem : diskBall.mem diskAction := by
  have h := RationalBall.mul_mem (RationalBall.between_mem pi_interval) radiusSquaredBall_mem
  have hh := RationalBall.add_mem (RationalBall.add_mem logRadiusBall_mem (RationalBall.neg_mem h))
    (RationalBall.mul_mem (RationalBall.pow_mem h 2) (RationalBall.point_mem (1/4)))
  change diskBall.mem _ at hh
  convert hh using 1
  rw [diskAction,← clipRadius_sq]
  push_cast
  ring

private theorem inversePiBall_mem : inversePiBall.mem (1/π) := by
  apply RationalBall.between_mem
  push_cast
  constructor
  · exact one_div_le_one_div_of_le pi_pos pi_interval.2
  · exact one_div_le_one_div_of_le (by norm_num [piLo]) pi_interval.1

/-- The circular and facet coefficients satisfy the original archive enclosures once the
straight-edge pressure enclosure is supplied. -/
theorem calibrated_coefficients (ha : Archive.alphaBounds.contains edgePressure) :
    Archive.betaBounds.contains angleCoefficient ∧ Archive.sector_gammaBounds.contains facetCoefficient := by
  have hp : pressureBall.mem edgePressure := RationalBall.between_mem ha
  have hb := RationalBall.add_mem (RationalBall.mul_mem (RationalBall.mul_mem
    (RationalBall.add_mem diskBall_mem (RationalBall.neg_mem circularLossBall_mem)) inversePiBall_mem)
    (RationalBall.point_mem (1/2))) (RationalBall.mul_mem (RationalBall.mul_mem hp radiusSquaredBall_mem)
      (RationalBall.point_mem (-1/2)))
  have hg := RationalBall.mul_mem (RationalBall.add_mem (RationalBall.add_mem
    (RationalBall.add_mem etaConstantBall_mem (RationalBall.neg_mem diskBall_mem)) circularLossBall_mem)
    (RationalBall.mul_mem hp (RationalBall.add_mem (RationalBall.mul_mem (RationalBall.between_mem pi_interval)
      radiusSquaredBall_mem) (RationalBall.point_mem (-1))))) (RationalBall.point_mem (1/6))
  constructor
  · have hh := RationalBall.enclosed (b:=Archive.betaBounds) hb (by decide +kernel) (by decide +kernel)
    convert hh using 1
    rw [angleCoefficient,clipRadius_sq]
    push_cast
    ring
  · have hh := RationalBall.enclosed (b:=Archive.sector_gammaBounds) hg (by decide +kernel) (by decide +kernel)
    convert hh using 1
    rw [facetCoefficient,clipRadius_sq]
    push_cast
    ring

end SphericalLogEnergy.Sector

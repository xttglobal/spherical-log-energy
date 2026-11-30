/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SectorHarmonicCoefficients
import HarmonicSeriesTail

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Finset Triangular

def RationalBall.between (lo hi : ℚ) : RationalBall := ⟨(lo+hi)/2,(hi-lo)/2⟩

theorem RationalBall.between_mem {lo hi : ℚ} {x : ℝ} (h : (lo:ℝ) ≤ x ∧ x ≤ hi) :
    (RationalBall.between lo hi).mem x := by
  dsimp [RationalBall.between,RationalBall.mem]
  push_cast
  rw [abs_le]
  constructor <;> linarith only [h.1,h.2]

def RationalBall.sum {ι : Type*} (s : Finset ι) (f : ι → RationalBall) : RationalBall :=
  ⟨∑ i ∈ s,(f i).center,∑ i ∈ s,(f i).error⟩

theorem RationalBall.sum_mem {ι : Type*} {s : Finset ι} {f : ι → RationalBall} {v : ι → ℝ}
    (h : ∀ i ∈ s,(f i).mem (v i)) : (RationalBall.sum s f).mem (∑ i ∈ s,v i) := by
  unfold RationalBall.sum RationalBall.mem
  push_cast
  rw [← sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum h)

def RationalBall.logOneSub (y : ℚ) (n : ℕ) : RationalBall :=
  ⟨-∑ i ∈ range n,y^(i+1)/(i+1),|y|^(n+1)/(1-|y|)⟩

theorem RationalBall.logOneSub_mem {y : ℚ} (hy : |y| < 1) (n : ℕ) :
    (RationalBall.logOneSub y n).mem (log (1-(y:ℝ))) := by
  have h : |(y:ℝ)| < 1 := by exact_mod_cast hy
  have hh := Real.abs_log_sub_add_sum_range_le h n
  dsimp [RationalBall.logOneSub,RationalBall.mem]
  push_cast
  simpa only [sub_neg_eq_add,add_comm] using hh

theorem RationalBall.enclosed {a : RationalBall} {b : Archive.Endpoints} {x : ℝ} (h : a.mem x)
    (hl : b.lo ≤ a.center-a.error) (hh : a.center+a.error ≤ b.hi) : b.contains x := by
  have hlo := (Rat.cast_le (K:=ℝ)).mpr hl
  have hhi := (Rat.cast_le (K:=ℝ)).mpr hh
  push_cast at hlo hhi
  have hmem := abs_le.mp h
  constructor <;> linarith only [hlo,hhi,hmem.1,hmem.2]

def logRadiusBall : RationalBall :=
  (RationalBall.logOneSub (1/2) 90).add ((RationalBall.point (-3/4)).mul (RationalBall.logOneSub (1/4) 60))

theorem logRadiusBall_mem : logRadiusBall.mem (log clipRadius) := by
  have h₂ := RationalBall.logOneSub_mem (by norm_num : |(1/2:ℚ)| < 1) 90
  have h₃ := RationalBall.logOneSub_mem (by norm_num : |(1/4:ℚ)| < 1) 60
  have hh := RationalBall.add_mem h₂ (RationalBall.mul_mem (RationalBall.point_mem (-3/4)) h₃)
  change logRadiusBall.mem _ at hh
  convert hh using 1
  rw [clipRadius,Real.log_sqrt (by unfold radiusSq; positivity),radiusSq,Real.log_div (by norm_num) (by positivity),
    Real.log_mul (by norm_num) (by positivity),Real.log_sqrt (by norm_num)]
  push_cast
  rw [show (1-1/2:ℝ) = 2⁻¹ by norm_num,show (1-1/4:ℝ) = 3/2^2 by norm_num,
    Real.log_inv,Real.log_div (by norm_num) (by norm_num),Real.log_pow]
  ring

def radiusSquaredBall := RationalBall.between (2/(3*sqrt3Hi)) (2/(3*sqrt3Lo))

theorem radiusSquaredBall_mem : radiusSquaredBall.mem radiusSq := by
  apply RationalBall.between_mem
  unfold radiusSq
  push_cast
  have hs : 0 < (sqrt3Lo:ℝ) := by norm_num [sqrt3Lo]
  constructor
  · gcongr
    exact sqrt3_interval.2
  · gcongr
    exact sqrt3_interval.1

def vertexTermBall (k : ℕ) : RationalBall :=
  let b := Archive.harmonicBounds[k]!
  ((RationalBall.between b.lo b.hi).mul (radiusSquaredBall.pow (3*(k+1)))).mul (.point ((-1:ℚ)^(k+1)))

theorem vertexTermBall_mem {k : ℕ} (hk : k < 12) : (vertexTermBall k).mem
    (latticeHarmonic (6*(k+1))*clipRadius^(6*(k+1))*(-1:ℝ)^(k+1)) := by
  have hh := RationalBall.between_mem (lattice_harmonics_enclosed ⟨k,hk⟩)
  have hv := RationalBall.mul_mem (RationalBall.mul_mem hh (RationalBall.pow_mem radiusSquaredBall_mem (3*(k+1))))
    (RationalBall.point_mem ((-1:ℚ)^(k+1)))
  change (vertexTermBall k).mem _ at hv
  rw [← clipRadius_sq,← pow_mul,show 2*(3*(k+1)) = 6*(k+1) by omega] at hv
  simpa [harmonicOrder] using hv

def coreShiftBall : RationalBall :=
  ((logRadiusBall.add (((RationalBall.between piLo piHi).mul radiusSquaredBall).mul (.point (-1/2)))).add
    (RationalBall.sum (range 12) vertexTermBall).neg).add ⟨0,1/10^19⟩

theorem coreShiftBall_encloses : Archive.CBounds.lo ≤ coreShiftBall.center-coreShiftBall.error ∧
    coreShiftBall.center+coreShiftBall.error ≤ Archive.CBounds.hi := by decide +kernel

end SphericalLogEnergy.Sector

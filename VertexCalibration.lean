/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CalibrationArithmetic
import ThetaHarmonicExpansion

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Triangular Finset

private theorem clip_pos : 0 < clipRadius := by unfold clipRadius radiusSq; positivity

private theorem clip_lt_spacing : clipRadius < spacing := by
  have hs : 0 < spacing := by unfold spacing; positivity
  by_contra! h
  have h₁ : 1 ≤ clipRadius/spacing := (one_le_div hs).mpr h
  have h₂ : 1 ≤ (clipRadius/spacing)^6 := one_le_pow₀ h₁
  rw [clip_spacing_ratio] at h₂
  norm_num at h₂

theorem vertexTrace_series {r : ℝ} (hr : 0 < r) (hR : r ≤ clipRadius) :
    vertexTrace r = singularRadial r+coreShift+
      ∑' k : ℕ, latticeHarmonic (6*(k+1))*r^(6*(k+1))*(-1:ℝ)^(k+1) := by
  have h := thetaPotential_on_ray hr (hR.trans_lt clip_lt_spacing) (π/6)
  have hcos (k : ℕ) : cos (((6*(k+1):ℕ):ℝ)*(π/6)) = (-1:ℝ)^(k+1) := by
    rw [show ((6*(k+1):ℕ):ℝ)*(π/6) = ((k+1:ℕ):ℝ)*π by push_cast; ring,Real.cos_nat_mul_pi]
  simp_rw [hcos] at h
  unfold vertexTrace singularRadial coreShift
  linarith

/-- The core shift lies in the exact pair of dyadic endpoints used by the archived circuit. -/
theorem coreShift_enclosed : Archive.CBounds.contains coreShift := by
  let f (k : ℕ) := latticeHarmonic (6*(k+1))*clipRadius^(6*(k+1))*(-1:ℝ)^(k+1)
  have hv := vertexTrace_series clip_pos (le_refl clipRadius)
  rw [vertexTrace_clip,singularRadial,clipRadius_sq] at hv
  change 0 = -log clipRadius+π*radiusSq/2+coreShift+∑' k,f k at hv
  have htail := radial_harmonic_tail clip_pos.le (le_refl clipRadius) (fun k => (-1:ℝ)^(k+1)) (by simp)
  have herr : (⟨0,1/10^19⟩ : RationalBall).mem ((∑ k ∈ range 12,f k) - ∑' k,f k) := by
    change |(∑ k ∈ range 12,f k)-(∑' k,f k)-(0:ℚ)| ≤ ((1/10^19:ℚ):ℝ)
    simpa only [Rat.cast_zero,sub_zero,abs_sub_comm,Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat] using htail
  have hs : (RationalBall.sum (range 12) vertexTermBall).mem (∑ k ∈ range 12,f k) :=
    RationalBall.sum_mem (fun _ hk => vertexTermBall_mem (mem_range.mp hk))
  have hp := RationalBall.mul_mem (RationalBall.mul_mem (RationalBall.between_mem pi_interval) radiusSquaredBall_mem)
    (RationalBall.point_mem (-1/2))
  have h := RationalBall.add_mem (RationalBall.add_mem (RationalBall.add_mem logRadiusBall_mem hp)
    (RationalBall.neg_mem hs)) herr
  apply RationalBall.enclosed (a:=coreShiftBall) _ coreShiftBall_encloses.1 coreShiftBall_encloses.2
  change coreShiftBall.mem _ at h
  convert h using 1
  push_cast
  linarith

end SphericalLogEnergy.Sector

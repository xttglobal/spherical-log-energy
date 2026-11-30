/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LatticeSector
import Mathlib.Analysis.Calculus.Deriv.Shift

noncomputable section
namespace SphericalLogEnergy.Sector
open Real

theorem harmonics_even (r u w : ℝ) : harmonics r (-u) w = harmonics r u w := by
  unfold harmonics
  simp only [mul_neg,cos_neg]

private theorem sectorLength_even (d θ : ℝ) : sectorLength d (-θ) = sectorLength d θ := by
  simp [sectorLength]

theorem trialRegular_reflect (d m w r θ : ℝ) :
    trialRegular d (-m) w r (-θ) = trialRegular d m w r θ := by
  simp only [trialRegular,sectorLength_even,show (-θ-(-m))/w = -((θ-m)/w) by ring,harmonics_even]

theorem sectorDirichlet_reflect (d m w θ : ℝ) :
    sectorDirichlet d (-m) w (-θ) = sectorDirichlet d m w θ := by
  unfold sectorDirichlet
  rw [sectorLength_even]
  apply intervalIntegral.integral_congr
  intro r _
  have hr : (fun s => trialRegular d (-m) w s (-θ)) = fun s => trialRegular d m w s θ :=
    funext fun s => trialRegular_reflect d m w s θ
  have ht : (fun t => trialRegular d (-m) w r t) = fun t => trialRegular d m w r (-t) :=
    funext fun t => by simpa only [neg_neg] using trialRegular_reflect d m w r (-t)
  simp only [hr,ht,deriv_comp_neg,neg_neg,neg_sq]

theorem straightAction_reflect (d m w : ℝ) : straightAction d (-m) w = straightAction d m w := by
  let f (m θ : ℝ) := π*(sectorLength d θ)^4/8-(sectorLength d θ)^2/2+
    log (sectorLength d θ)/(2*π)-edgeTrace (sectorLength d θ)*((sectorLength d θ)^2-1/π)-
    sectorDirichlet d m w θ/(2*π)
  change (∫ θ in (-m-w)..(-m+w), f (-m) θ) = (∫ θ in (m-w)..(m+w), f m θ)
  have h : ∀ θ, f (-m) θ = f m (-θ) := fun θ => by
    dsimp [f]
    rw [sectorLength_even,← sectorDirichlet_reflect d m w (-θ),neg_neg]
  simp_rw [h]
  rw [intervalIntegral.integral_comp_neg,show -(-m+w) = m-w by ring,show -(-m-w) = m+w by ring]

theorem exactMargin_reflect (d m w : ℝ) : exactMargin d (-m) w = exactMargin d m w := by
  have ha : flatArea d (-m) w = flatArea d m w := by
    unfold flatArea
    rw [show -m+w = -(m-w) by ring,show -m-w = -(m+w) by ring,tan_neg,tan_neg]
    ring
  rw [exactMargin,straightAction_reflect,ha,exactMargin]

/-- The midpoint component of the true margin gradient vanishes at every centered sector,
in particular at the reference hexagon. -/
theorem exactMargin_midpoint_stationary (d w : ℝ) :
    deriv (fun m => exactMargin d m w) 0 = 0 := by
  have h := deriv_comp_neg (fun m => exactMargin d m w) 0
  simp only [neg_zero,exactMargin_reflect] at h
  linarith

end SphericalLogEnergy.Sector

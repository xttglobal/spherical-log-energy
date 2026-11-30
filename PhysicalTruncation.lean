/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhysicalActionIdentity
import ActionErrorRegularity
import ReferenceErrorDirections

noncomputable section
namespace SphericalLogEnergy.Sector
open Set Metric Real

/-- The archived physical finite action approximates the full, calibrated straight
sector, with a uniform error below the least positive archive margin. -/
theorem exactMargin_finite_error {d m w : ℝ} (ha : Admissible d m w) :
    |exactMargin d m w-latticeModel.finiteAction d m w|≤19/10^14 := by
  have H : ComplexParameters d m w d m w := ⟨ha,by norm_num,by norm_num,by norm_num⟩
  have h := complex_action_error_bound H
  rw [←physical_action_error_identity H ha.width (raySeriesError_continuousOn H),
    Complex.norm_real,Real.norm_eq_abs] at h
  exact h

theorem exactMargin_lower_of_finite_lower {d m w b : ℝ} (ha : Admissible d m w)
    (hf : b≤latticeModel.finiteAction d m w) : b-19/10^14≤exactMargin d m w := by
  linarith only [(abs_le.mp (exactMargin_finite_error ha)).1,hf]

theorem exactMargin_of_finite_lower {d m w : ℝ} (ha : Admissible d m w)
    (hf : 1/10^10≤latticeModel.finiteAction d m w) : 0≤exactMargin d m w := by
  exact (by norm_num : (0:ℝ)≤1/10^10-19/10^14).trans (exactMargin_lower_of_finite_lower ha hf)

/-- The curvature error along every real direction in the local box, with
the direction length measured in the parameter sup norm. -/
theorem physical_directional_error {d m w : ℝ} (hb : localBox.Contains d m w) (x y z : ℝ) :
    let g := fun t : ℝ => exactMargin (d+t*x) (m+t*y) (w+t*z)-
      latticeModel.finiteAction (d+t*x) (m+t*y) (w+t*z)
    ContDiffAt ℝ 2 g 0 ∧ |deriv (deriv g) 0|≤(38/10^8)*directionMax x y z^2 :=
  reference_line_error_of_extension (f:=fun a b c => exactMargin a b c-latticeModel.finiteAction a b c)
    (F:=complexActionError)
    (fun _ _ _ H => complex_action_error_bound H)
    (fun hU hd hm hw H => complexActionError_differentiableOn hU hd hm hw H)
    (fun _ _ _ H hw => physical_action_error_identity H hw (raySeriesError_continuousOn H)) hb x y z

end SphericalLogEnergy.Sector

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphereChart

noncomputable section
namespace SphericalLogEnergy
open Filter Set

/-- Squared local length multiplier, using the chord metric in the chart. -/
def chartAreaDensity (z : ℂ) : ℝ := (2/(1+‖z‖^2))^2

theorem chartMetricLimit (p : Point) (z : ℂ) :
    Filter.Tendsto (fun w : ℂ => dist (chartPoint p w) (chartPoint p z) / ‖w-z‖)
      (nhdsWithin z {z}ᶜ) (nhds (2/(1+‖z‖^2))) := by
  have hc : Continuous (fun w : ℂ => 2/(chartScale w*chartScale z)) := by
    apply continuous_const.div
    · unfold chartScale
      fun_prop
    · exact fun w => mul_ne_zero (chartScale_pos w).ne' (chartScale_pos z).ne'
  have he := (hc.continuousAt (x := z)).continuousWithinAt (s := {z}ᶜ) |>.tendsto
  rw [← sq, chartScale_sq] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hn : ‖w-z‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (by simpa using hw))
  rw [chartPoint_dist, mul_div_cancel_right₀ _ hn]

end SphericalLogEnergy

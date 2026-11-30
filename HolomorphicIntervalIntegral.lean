/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

noncomputable section
namespace SphericalLogEnergy.Sector
open Set Metric Filter MeasureTheory
open scoped Topology Interval

/-- A common bound on a complex parameter disk supplies the uniform derivative
majorant needed to differentiate a real interval integral. Measurability of the
derivative sections follows by taking limits of their measurable slopes. -/
theorem holomorphic_interval_integral {F : ℂ → ℝ → ℂ} {z : ℂ} {r C a b : ℝ} (hr : 0<r)
    (hm : ∀ w∈ball z r, IntervalIntegrable (F w) volume a b)
    (hd : ∀ w∈ball z r, ∀ x∈uIcc a b, DifferentiableAt ℂ (fun v => F v x) w)
    (hb : ∀ w∈ball z r, ∀ x∈uIcc a b, ‖F w x‖≤C) :
    DifferentiableAt ℂ (fun v => ∫ x in a..b,F v x) z := by
  classical
  let I := Ι a b
  let μ : Measure ℝ := volume.restrict I
  let D (w : ℂ) (x : ℝ) := deriv (fun v => F v x) w
  have hz : z∈ball z r := mem_ball_self hr
  have hm' (w : ℂ) (hw : w∈ball z r) : AEStronglyMeasurable (F w) μ :=
    (intervalIntegrable_iff.mp (hm w hw)).aestronglyMeasurable
  let S (w : ℂ) (x : ℝ) := if w∈ball z r then (w-z)⁻¹*(F w x-F z x) else 0
  have hDm : AEStronglyMeasurable (D z) μ := by
    apply aestronglyMeasurable_of_tendsto_ae (𝓝[≠] z) (f:=S)
    · intro w
      by_cases hw : w∈ball z r
      · simpa only [S,if_pos hw,Pi.sub_apply] using (hm' w hw |>.sub (hm' z hz)).const_mul (w-z)⁻¹
      · simp only [S,if_neg hw]; exact aestronglyMeasurable_const
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_uIoc] with x hx
      have hh := hasDerivAt_iff_tendsto_slope.mp (hd z hz x (uIoc_subset_uIcc hx)).hasDerivAt
      apply hh.congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hr)] with w hw
      simp only [S,if_pos hw,slope,smul_eq_mul,vsub_eq_sub]
  have hbound (x : ℝ) (hx : x∈uIcc a b) (w : ℂ) (hw : w∈ball z (r/2)) :
      ‖D w x‖≤C/(r/2) := by
    have hin : closedBall w (r/2) ⊆ ball z r := by
      intro v hv
      have h₁ := mem_closedBall.mp hv
      have h₂ := mem_ball.mp hw
      apply mem_ball.mpr
      linarith [dist_triangle v w z]
    have hf : DifferentiableOn ℂ (fun v => F v x) (ball z r) :=
      fun v hv => (hd v hv x hx).differentiableWithinAt
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr) (hf.diffContOnCl_ball hin)
      (fun v hv => hb v (hin (sphere_subset_closedBall hv)) x hx)
  have H := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=volume) (F:=F) (F':=D) (bound:=fun _ => C/(r/2)) (a:=a) (b:=b)
    (ball_mem_nhds z (half_pos hr)) (Filter.Eventually.mono (ball_mem_nhds z hr) hm')
    (hm z hz) hDm (ae_of_all _ fun x hx w hw => hbound x (uIoc_subset_uIcc hx) w hw)
    intervalIntegrable_const (ae_of_all _ fun x hx w hw =>
      (hd w (ball_subset_ball (by linarith : r/2≤r) hw) x (uIoc_subset_uIcc hx)).hasDerivAt)
  exact H.2.differentiableAt

end SphericalLogEnergy.Sector

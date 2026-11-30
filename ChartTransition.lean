/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ChartMetric
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.MeasureTheory.Function.Jacobian

noncomputable section
namespace SphericalLogEnergy
open Complex Set MeasureTheory
open scoped ComplexConjugate

/-- Change of stereographic pole from infinity to the finite point w. -/
def switchPole (w z : ℂ) := conj w + ((1+‖w‖^2:ℝ):ℂ)/(z-w)

theorem switchPole_ratio (w : ℂ) {z : ℂ} (hne : z ≠ w) :
    switchPole w z = (1+conj w*z)/(z-w) := by
  have h : ((‖w‖^2:ℝ):ℂ) = conj w*w := by
    rw [← normSq_eq_norm_sq,normSq_eq_conj_mul_self]
  unfold switchPole
  push_cast
  rw [show (‖w‖:ℂ)^2 = conj w*w by exact_mod_cast h]
  field_simp [sub_ne_zero.mpr hne]
  ring

theorem switchPole_scale (w : ℂ) {z : ℂ} (hne : z ≠ w) :
    1+‖switchPole w z‖^2 = (1+‖w‖^2)*(1+‖z‖^2)/‖z-w‖^2 := by
  rw [switchPole_ratio w hne, norm_div, div_pow]
  field_simp [norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)]
  simp only [← normSq_eq_norm_sq,normSq_apply, sub_re,sub_im,add_re,add_im,mul_re,mul_im,
    one_re,one_im,conj_re,conj_im]
  ring

private def switchDeriv (w z : ℂ) := -((1+‖w‖^2:ℝ):ℂ)/(z-w)^2

private def switchRealDeriv (w z : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.toSpanSingleton ℂ (switchDeriv w z)).restrictScalars ℝ

private theorem switch_hasDeriv (w : ℂ) {z : ℂ} (hne : z ≠ w) :
    HasFDerivAt (switchPole w) (switchRealDeriv w z) z := by
  have h₁ := (hasDerivAt_const z ((1+‖w‖^2:ℝ):ℂ)).div
    ((hasDerivAt_id z).sub_const w) (sub_ne_zero.mpr hne)
  have h : HasDerivAt (switchPole w) (switchDeriv w z) z := by
    apply (h₁.const_add (conj w)).congr_deriv
    simp [switchDeriv]
  exact h.hasFDerivAt.restrictScalars ℝ

private theorem switch_det (w z : ℂ) :
    (switchRealDeriv w z).det = ((1+‖w‖^2)/‖z-w‖^2)^2 := by
  have hp : 0 ≤ 1+‖w‖^2 := by positivity
  simp [switchRealDeriv,ContinuousLinearMap.det,LinearMap.det_restrictScalars,Algebra.norm_complex_eq,
    normSq_eq_norm_sq,switchDeriv]
  rw [show -(‖w‖:ℂ)^2 + -1 = -((1+‖w‖^2:ℝ):ℂ) by push_cast; ring,
    norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp,div_pow]

private theorem switch_bij (w : ℂ) : BijOn (switchPole w) {w}ᶜ {conj w}ᶜ := by
  have hpos : (0:ℝ) < 1+‖w‖^2 := by positivity
  have hC : ((1+‖w‖^2:ℝ):ℂ) ≠ 0 := ofReal_ne_zero.mpr hpos.ne'
  have hC' : 1+(‖w‖:ℂ)^2 ≠ 0 := by exact_mod_cast hpos.ne'
  constructor
  · intro z hz
    simpa [switchPole,hC'] using (sub_ne_zero.mpr (show z ≠ w from hz))
  constructor
  · intro x hx y hy he
    change conj w+_ = conj w+_ at he
    have hq := add_left_cancel he
    rw [div_eq_mul_inv,div_eq_mul_inv] at hq
    exact sub_left_inj.mp (inv_inj.mp (mul_left_cancel₀ hC hq))
  · intro y hy
    have hn : y-conj w ≠ 0 := sub_ne_zero.mpr (show y ≠ conj w from hy)
    refine ⟨w+((1+‖w‖^2:ℝ):ℂ)/(y-conj w), ?_, ?_⟩
    · simpa [hC'] using hn
    · simp only [switchPole,add_sub_cancel_left]
      field_simp
      <;> ring

/-- The chordal area element is invariant under a change of chart pole. -/
theorem switchPole_integral (w : ℂ) (f : ℂ → ℝ) :
    (∫ z : ℂ, chartAreaDensity z*f z) = ∫ z : ℂ, chartAreaDensity z*f (switchPole w z) := by
  have hb := switch_bij w
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume
    ((measurableSet_singleton w).compl)
    (fun z hz => (switch_hasDeriv w (show z ≠ w from hz)).hasFDerivWithinAt) hb.injOn
    (fun z : ℂ => chartAreaDensity z*f z)
  rw [hb.image_eq,restrict_compl_singleton,restrict_compl_singleton] at h
  rw [h]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne w] with z hz
  rw [smul_eq_mul,switch_det,abs_of_nonneg (sq_nonneg _)]
  unfold chartAreaDensity
  rw [switchPole_scale w hz]
  have ha : (1+‖w‖^2) ≠ 0 := by positivity
  have hq : 1+‖z‖^2 ≠ 0 := by positivity
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)
  field_simp
  <;> ring

theorem switchPole_chord (p : Point) (w : ℂ) {z : ℂ} (hne : z ≠ w) :
    dist (chartPoint p z) (chartPoint p w) = dist (chartPoint p (switchPole w z)) p := by
  rw [chartPoint_dist,chartPoint_dist_pole]
  have hd := switchPole_scale w hne
  rw [← chartScale_sq,← chartScale_sq,← chartScale_sq] at hd
  have h₁ := chartScale_pos (switchPole w z)
  have h₂ := chartScale_pos z
  have h₃ := chartScale_pos w
  have h : chartScale (switchPole w z)*‖z-w‖ = chartScale w*chartScale z := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,hd]
    field_simp [norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)]
  field_simp
  linarith

end SphericalLogEnergy

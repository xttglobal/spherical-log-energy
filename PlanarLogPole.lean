/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The distributional Laplacian of a logarithmic pole on the complex plane.
The smooth regularization and its radial kernel give the normalization relative to Lebesgue area. -/

noncomputable section
namespace SphericalLogEnergy.PlanarLogPole

open Set MeasureTheory Real
private def radialError (δ r : ℝ) := |log (max δ r) - log r|

private def weightedError (δ r : ℝ) := r * log δ - r * log r

private theorem continuous_weightedError (δ : ℝ) : Continuous (weightedError δ) :=
  (continuous_id.mul continuous_const).sub continuous_mul_log

private theorem radialError_eqOn (δ : ℝ) :
    EqOn (fun r ↦ r * radialError δ r) ((Ioc 0 δ).indicator (weightedError δ)) (Ioi 0) := by
  intro r (hr : 0 < r)
  by_cases h : r ≤ δ
  · rw [indicator_of_mem (show r ∈ Ioc 0 δ from ⟨hr, h⟩)]
    simp only [radialError, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr (log_le_log hr h)),
      weightedError, mul_sub]
  · rw [indicator_of_notMem (show r ∉ Ioc 0 δ from fun hmem ↦ h hmem.2)]
    simp [radialError, max_eq_right (le_of_not_ge h)]

theorem integrable_logTruncation {δ : ℝ} (hδ : 0 < δ) (b : ℂ) :
    Integrable (fun z : ℂ ↦ |log (max δ ‖z - b‖) - log ‖z - b‖|) := by
  have hi : IntegrableOn (weightedError δ) (Ioc 0 δ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).mp
      ((continuous_weightedError δ).intervalIntegrable ..)
  have h0 : Integrable (fun z : ℂ ↦ radialError δ ‖z‖) := by
    rw [integrable_fun_norm_addHaar (volume : Measure ℂ) (f := radialError δ)]
    simp only [Complex.finrank_real_complex, Nat.reduceSub, pow_one, smul_eq_mul]
    exact (integrableOn_congr_fun (radialError_eqOn δ) measurableSet_Ioi).mpr
      ((integrable_indicator_iff measurableSet_Ioc).mpr hi).integrableOn
  exact h0.comp_sub_right b

/-! The regularized Laplacian and Green's integration-by-parts identity. -/
open MeasureTheory InnerProductSpace
open scoped Laplacian

/-- A smooth approximation to the planar logarithmic pole. -/
def smoothLog (ε : ℝ) (z : ℂ) : ℝ := (1/2 : ℝ) * Real.log (ε^2 + ‖z‖^2)

private def den (ε : ℝ) (z : ℂ) := ε^2 + (z.re*z.re + z.im*z.im)

private theorem den_eq (ε : ℝ) (z : ℂ) : den ε z = ε^2 + ‖z‖^2 := by
  simp only [den, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

private theorem den_pos {ε : ℝ} (hε : 0 < ε) (z : ℂ) : 0 < den ε z := by
  rw [den_eq]; positivity

theorem contDiff_smoothLog {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 2 (smoothLog ε) := by
  change ContDiff ℝ 2 (fun z : ℂ ↦ (1/2 : ℝ) * Real.log (ε^2 + ‖z‖^2))
  simp_rw [← den_eq]
  have hr : ContDiff ℝ 2 (fun z : ℂ ↦ z.re) := Complex.reCLM.contDiff
  have hi : ContDiff ℝ 2 (fun z : ℂ ↦ z.im) := Complex.imCLM.contDiff
  have hd : ContDiff ℝ 2 (den ε) := contDiff_const.add ((hr.mul hr).add (hi.mul hi))
  exact contDiff_const.mul (hd.log fun z ↦ (den_pos hε z).ne')

private def D (v : ℂ) (f : ℂ → ℝ) (z : ℂ) := fderiv ℝ f z v

private theorem D_contDiff {f : ℂ → ℝ} {n : ℕ} (hf : ContDiff ℝ (n+1 : ℕ) f) (v : ℂ) :
    ContDiff ℝ n (D v f) := by
  exact (hf.fderiv_right (m := n) (by simp)).clm_apply contDiff_const

private theorem lap_eq (f : ℂ → ℝ) (hf : ContDiff ℝ 2 f) (z : ℂ) :
    (Δ f) z = D 1 (D 1 f) z + D Complex.I (D Complex.I f) z := by
  have hc : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hd := (hc.differentiable (by norm_num)) z
  have h (v : ℂ) : D v (D v f) z = fderiv ℝ (fderiv ℝ f) z v v := by
    unfold D
    rw [fderiv_clm_apply (u := fun _ ↦ v) hd (differentiableAt_const _)]
    simp
  simp [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply, h]

theorem continuous_test_laplacian {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ) :
    Continuous (Δ ψ) := by
  have h (v : ℂ) := (D_contDiff (n := 0) (D_contDiff (n := 1) hψ v) v).continuous
  rw [show (Δ ψ) = D 1 (D 1 ψ) + D Complex.I (D Complex.I ψ) from funext (lap_eq _ hψ)]
  exact (h 1).add (h Complex.I)

theorem compactSupport_test_laplacian {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hK : HasCompactSupport ψ) : HasCompactSupport (Δ ψ) := by
  rw [show (Δ ψ) = D 1 (D 1 ψ) + D Complex.I (D Complex.I ψ) from funext (lap_eq _ hψ)]
  exact ((hK.fderiv_apply ℝ 1).fderiv_apply ℝ 1).add
    ((hK.fderiv_apply ℝ Complex.I).fderiv_apply ℝ Complex.I)

private def dot (v z : ℂ) := z.re*v.re + z.im*v.im

private theorem D_smoothLog {ε : ℝ} (hε : 0 < ε) (v : ℂ) :
    D v (smoothLog ε) = fun z ↦ dot v z / den ε z := by
  funext z
  have hR := (Complex.reCLM.hasFDerivAt (x := z)).mul (Complex.reCLM.hasFDerivAt (x := z))
  have hI := (Complex.imCLM.hasFDerivAt (x := z)).mul (Complex.imCLM.hasFDerivAt (x := z))
  have hd := (hR.add hI).const_add (ε^2)
  have hl := (hd.log ((den_pos hε z).ne')).const_mul (1/2 : ℝ)
  change HasFDerivAt (fun x : ℂ ↦ (1/2 : ℝ) * Real.log (den ε x)) _ z at hl
  have hh : smoothLog ε = fun x : ℂ ↦ (1/2 : ℝ) * Real.log (den ε x) := by
    funext x; rw [smoothLog, den_eq]
  rw [D, hh, hl.fderiv]
  simp [dot, den, div_eq_mul_inv]
  ring

private theorem D_twice {ε : ℝ} (hε : 0 < ε) (v z : ℂ) :
    D v (D v (smoothLog ε)) z =
      ((v.re^2 + v.im^2)*den ε z - 2*(dot v z)^2) / (den ε z)^2 := by
  have hR := (Complex.reCLM.hasFDerivAt (x := z)).mul (Complex.reCLM.hasFDerivAt (x := z))
  have hI := (Complex.imCLM.hasFDerivAt (x := z)).mul (Complex.imCLM.hasFDerivAt (x := z))
  have hN := ((Complex.reCLM.hasFDerivAt (x := z)).mul_const v.re).add
    ((Complex.imCLM.hasFDerivAt (x := z)).mul_const v.im)
  have hi := (hasDerivAt_inv (den_pos hε z).ne').comp_hasFDerivAt z ((hR.add hI).const_add (ε^2))
  have hh := hN.mul hi
  change HasFDerivAt (fun x : ℂ ↦ dot v x * (den ε x)⁻¹) _ z at hh
  rw [D_smoothLog hε, D]
  simp_rw [div_eq_mul_inv (dot v _) (den ε _)]
  rw [hh.fderiv]
  simp [dot, den, div_eq_mul_inv]
  have hd : ε^2 + (z.re*z.re + z.im*z.im) ≠ 0 := (den_pos hε z).ne'
  field_simp [hd]
  ring

/-- Pointwise planar Laplacian of the smoothed logarithm, in physical coordinates. -/
theorem laplacian_smoothLog {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    (Δ (smoothLog ε)) z = 2*ε^2/(ε^2 + ‖z‖^2)^2 := by
  rw [lap_eq _ (contDiff_smoothLog hε), D_twice hε, D_twice hε, ← den_eq ε z]
  simp [dot]
  field_simp [(den_pos hε z).ne']
  unfold den
  ring

private theorem compact_integral {f g : ℂ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hK : HasCompactSupport g) : Integrable (fun z ↦ f z * g z) :=
  (hf.mul hg).integrable_of_hasCompactSupport (hK.mul_left (f := f))

private theorem ibp {f g : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hK : HasCompactSupport g) (v : ℂ) :
    (∫ z, f z * D v g z) = -(∫ z, D v f z * g z) := by
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact compact_integral (D_contDiff (n := 0) hf v).continuous hg.continuous hK
  · exact compact_integral hf.continuous (D_contDiff (n := 0) hg v).continuous (hK.fderiv_apply _ v)
  · exact compact_integral hf.continuous hg.continuous hK
  · exact fun z _ ↦ hf.differentiable (by norm_num) z
  · exact fun z _ ↦ hg.differentiable (by norm_num) z

/-- Green's symmetry on the entire plane for a compactly supported test function. -/
theorem integral_mul_laplacian {f ψ : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (hψ : ContDiff ℝ 2 ψ)
    (hK : HasCompactSupport ψ) : (∫ z, f z * (Δ ψ) z) = ∫ z, ψ z * (Δ f) z := by
  have adj (v : ℂ) : (∫ z, f z * D v (D v ψ) z) = ∫ z, D v (D v f) z * ψ z := by
    rw [ibp (hf.of_le (by norm_num)) (D_contDiff (n := 1) hψ v) (hK.fderiv_apply _ v),
      ibp (D_contDiff (n := 1) hf v) (hψ.of_le (by norm_num)) hK, neg_neg]
  have cont {g : ℂ → ℝ} (hg : ContDiff ℝ 2 g) (v : ℂ) : Continuous (D v (D v g)) :=
    (D_contDiff (n := 0) (D_contDiff (n := 1) hg v) v).continuous
  have il (v : ℂ) := compact_integral hf.continuous (cont hψ v) ((hK.fderiv_apply ℝ v).fderiv_apply ℝ v)
  have ir (v : ℂ) := compact_integral (cont hf v) hψ.continuous hK
  simp_rw [lap_eq _ hψ, mul_add]
  rw [integral_add (il 1) (il _), adj, adj, ← integral_add (ir 1) (ir _)]
  apply integral_congr_ae
  filter_upwards with z
  rw [lap_eq _ hf]
  ring

theorem integral_smoothLog_laplacian {ε : ℝ} (hε : 0 < ε) {ψ : ℂ → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hK : HasCompactSupport ψ) :
    (∫ z : ℂ, smoothLog ε z * (Δ ψ) z) = ∫ z, ψ z * (2*ε^2/(ε^2+‖z‖^2)^2) := by
  simpa only [← laplacian_smoothLog hε] using integral_mul_laplacian (contDiff_smoothLog hε) hψ hK

/-! Mass and concentration of the radial kernel. -/
open Filter
open scoped Topology BoundedContinuousFunction

/-- The regularized Laplacian density, normalized with respect to planar area. -/
def logLaplacianKernel (ε : ℝ) (z : ℂ) : ℝ := 2*ε^2/(ε^2 + ‖z‖^2)^2

private theorem kernel_one :
    logLaplacianKernel 1 = fun z : ℂ => 2/(1+‖z‖^2)^2 := by
  funext z
  simp [logLaplacianKernel]

private theorem kernel_ray_integral :
    IntegrableOn (fun r : ℝ => r * (2/(1+r^2)^2)) (Ioi 0) ∧
    (∫ r in Ioi (0:ℝ), r * (2/(1+r^2)^2)) = 1 := by
  let g (r : ℝ) := -(1+r^2)⁻¹
  have hdiff (r : ℝ) : HasDerivAt g (r * (2/(1+r^2)^2)) r := by
    have h₀ : 1+r^2 ≠ 0 := by positivity
    have h : HasDerivAt (fun t : ℝ => 1+t^2) (2*r) r := by
      simpa using ((hasDerivAt_id r).pow 2).const_add 1
    have hh : HasDerivAt g (-(-(2*r)/(1+r^2)^2)) r := (h.inv h₀).neg
    convert hh using 1
    ring
  have hpos (r : ℝ) (hr : r ∈ Ioi 0) : 0 ≤ r * (2/(1+r^2)^2) :=
    mul_nonneg hr.le (by positivity)
  have hlim : Tendsto g atTop (𝓝 0) := by
    have hl : Tendsto (fun r : ℝ => 1+r^2) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop (by decide))
    simpa [g, Function.comp_def] using (tendsto_inv_atTop_zero.comp hl).neg
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' (fun r _ => hdiff r) hpos hlim, by
    simpa [g] using integral_Ioi_of_hasDerivAt_of_nonneg' (fun r _ => hdiff r) hpos hlim⟩

theorem logLaplacianKernel_one_integrable : Integrable (logLaplacianKernel 1) volume := by
  have h := (integrable_fun_norm_addHaar (volume : Measure ℂ)
    (f := fun r : ℝ => 2/(1+r^2)^2)).mpr
  rw [kernel_one]
  apply h
  simpa [Complex.finrank_real_complex, smul_eq_mul] using kernel_ray_integral.1

theorem integral_logLaplacianKernel_one : ∫ z : ℂ, logLaplacianKernel 1 z = 2*π := by
  simp only [logLaplacianKernel, one_pow, mul_one]
  rw [integral_fun_norm_addHaar (volume : Measure ℂ) (fun r : ℝ => 2/(1+r^2)^2)]
  have hmass : (volume : Measure ℂ).real (Metric.ball 0 1) = π := by simp [Measure.real]
  simp [Complex.finrank_real_complex, smul_eq_mul, hmass, kernel_ray_integral.2]

theorem integral_logLaplacianKernel_scale {ε : ℝ} (he : 0 < ε) (f : ℂ → ℝ) :
    (∫ z, f z * logLaplacianKernel ε z) = ∫ z, f (ε • z) * logLaplacianKernel 1 z := by
  have hscale (z : ℂ) : ε^2 * logLaplacianKernel ε (ε • z) = logLaplacianKernel 1 z := by
    simp only [logLaplacianKernel, norm_smul, Real.norm_eq_abs, abs_of_pos he, one_pow, mul_one]
    have h₀ : ε^2 + (ε*‖z‖)^2 = ε^2*(1+‖z‖^2) := by ring
    rw [h₀]
    field_simp
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure ℂ)
    (fun z => f z * logLaplacianKernel ε z) ε (hR := he.le)
  simp only [Complex.finrank_real_complex, smul_eq_mul] at h
  calc _ = ε^2 * (∫ z, f (ε • z) * logLaplacianKernel ε (ε • z)) := by
              rw [h]; field_simp
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      rw [← hscale z]
      ring

/-- As the regularization radius decreases, the Laplacian converges to a point charge
of mass 2π, tested against any bounded continuous function. -/
theorem logLaplacianKernel_tendsto (f : ℂ →ᵇ ℝ) {ε : ℕ → ℝ}
    (hp : ∀ n, 0 < ε n) (hc : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, f z * logLaplacianKernel (ε n) z) atTop (𝓝 (2*π*f 0)) := by
  have hk : Continuous (logLaplacianKernel 1) := by
    rw [kernel_one]
    exact continuous_const.div ((continuous_const.add (continuous_norm.pow 2)).pow 2)
      (fun _ => pow_ne_zero _ (by positivity))
  have lim := tendsto_integral_of_dominated_convergence (μ := (volume : Measure ℂ))
    (F := fun n (z : ℂ) => f (ε n • z) * logLaplacianKernel 1 z)
    (f := fun z : ℂ => f 0 * logLaplacianKernel 1 z)
    (fun z : ℂ => ‖f‖ * logLaplacianKernel 1 z)
    (fun n => ((f.continuous.comp (continuous_const_smul _)).mul hk).aestronglyMeasurable)
    (logLaplacianKernel_one_integrable.const_mul _) (fun n => ae_of_all _ fun z => by
      rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ logLaplacianKernel 1 z by
        unfold logLaplacianKernel; positivity)]
      exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (by unfold logLaplacianKernel; positivity))
    (ae_of_all _ fun z => by
      have hz : Tendsto (fun n => ε n • z) atTop (𝓝 0) := by simpa using hc.smul_const z
      exact ((f.continuous.tendsto 0).comp hz).mul_const _)
  simp_rw [integral_logLaplacianKernel_scale (hp _) f]
  rw [integral_const_mul, integral_logLaplacianKernel_one, mul_comm (f 0)] at lim
  exact lim

/-! Convergence of the regularized potential against compactly supported tests. -/

/-- A translated logarithmic pole is absolutely integrable against each test. -/
theorem integrable_logPole_mul_test (b : ℂ) {g : ℂ → ℝ} (hg : Continuous g)
    (hs : HasCompactSupport g) : Integrable (fun z ↦ Real.log ‖z-b‖ * g z) := by
  let T := fun z : ℂ ↦ Real.log (max 1 ‖z-b‖)
  have hc : Continuous T := (continuous_const.max (continuous_id.sub continuous_const).norm).log
    (fun z ↦ (zero_lt_one.trans_le (le_max_left 1 ‖z-b‖)).ne')
  have hT : Integrable (fun z ↦ T z * g z) :=
    (hc.mul hg).integrable_of_hasCompactSupport hs.mul_left
  have hD : Integrable (fun z : ℂ ↦ T z - Real.log ‖z-b‖) := by
    apply (integrable_norm_iff (by dsimp [T]; fun_prop)).mp
    exact integrable_logTruncation zero_lt_one b
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hg
  apply (hT.sub (hD.mul_bdd hg.aestronglyMeasurable (ae_of_all _ hC))).congr
  filter_upwards with z
  change T z * g z - (T z - Real.log ‖z-b‖) * g z = _
  ring

/-- The smoothed logarithm converges distributionally against continuous compactly
supported tests, including tests which are nonzero at the pole. -/
theorem tendsto_smoothLog_test {g : ℂ → ℝ} (hg : Continuous g) (hs : HasCompactSupport g) :
    Tendsto (fun ε : ℝ ↦ ∫ z : ℂ, ((1/2:ℝ) * Real.log (ε^2 + ‖z‖^2)) * g z)
      (𝓝[>] 0) (𝓝 (∫ z : ℂ, Real.log ‖z‖ * g z)) := by
  let U := fun (z : ℂ) ↦ (1/2:ℝ) * Real.log (1 + ‖z‖^2)
  have hU : Continuous U := continuous_const.mul ((continuous_const.add (continuous_norm.pow 2)).log
    (fun z : ℂ ↦ (show 0 < 1 + ‖z‖^2 by positivity).ne'))
  have hi : Integrable (fun z : ℂ ↦ Real.log ‖z‖ * g z) := by
    simpa using integrable_logPole_mul_test 0 hg hs
  have hUtest : Integrable (fun z ↦ U z * g z) :=
    (hU.mul hg).integrable_of_hasCompactSupport hs.mul_left
  have hne : ∀ᵐ z : ℂ, z ≠ 0 := by
    change ({0} : Set ℂ)ᶜ ∈ ae volume
    exact compl_mem_ae_iff.mpr (measure_singleton _)
  apply tendsto_integral_filter_of_dominated_convergence
    (fun z : ℂ ↦ ‖Real.log ‖z‖ * g z‖ + ‖U z * g z‖) (Eventually.of_forall (fun ε ↦ by
      apply Measurable.aestronglyMeasurable; fun_prop))
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds (show (0:ℝ)<1 by norm_num))] with ε hε he
    filter_upwards [hne] with z hz
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hlo := Real.log_le_log (sq_pos_of_pos hn) (show ‖z‖^2 ≤ ε^2+‖z‖^2 by nlinarith [sq_nonneg ε])
    have hhi := Real.log_le_log (show 0 < ε^2+‖z‖^2 by positivity)
      (show ε^2+‖z‖^2 ≤ 1+‖z‖^2 by have : 0 < ε := hε; nlinarith [sq_nonneg (ε-1), mul_nonneg this.le (sub_nonneg.mpr he.le)])
    rw [Real.log_pow] at hlo
    norm_num at hlo
    have hl : Real.log ‖z‖ ≤ (1/2:ℝ)*Real.log (ε^2+‖z‖^2) := by linarith
    have hu : (1/2:ℝ)*Real.log (ε^2+‖z‖^2) ≤ U z := by dsimp [U]; linarith
    have hA : |(1/2:ℝ)*Real.log (ε^2+‖z‖^2)| ≤ |Real.log ‖z‖| + |U z| := by
      apply abs_le.mpr
      constructor
      · exact le_trans (by linarith only [neg_le_abs (Real.log ‖z‖), abs_nonneg (U z)]) hl
      · exact hu.trans (by linarith only [le_abs_self (U z), abs_nonneg (Real.log ‖z‖)])
    simpa [norm_mul, Real.norm_eq_abs, add_mul] using mul_le_mul_of_nonneg_right hA (norm_nonneg (g z))
  · exact hi.norm.add hUtest.norm
  · filter_upwards [hne] with z hz
    have hc : ContinuousAt (fun ε : ℝ ↦ ((1/2:ℝ) * Real.log (ε^2 + ‖z‖^2)) * g z) 0 := by
      fun_prop (disch := simp [hz])
    simpa [Real.log_pow] using hc.continuousWithinAt (s := Ioi 0) |>.tendsto

/-- The logarithmic pole is the fundamental solution with the planar 2π convention. -/
theorem integral_log_laplacian_pole_zero {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hK : HasCompactSupport ψ) :
    (∫ z : ℂ, log ‖z‖ * (Δ ψ) z) = 2*π*ψ 0 := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hψ.continuous.continuousOn
  have hb (z : ℂ) : ‖ψ z‖ ≤ max C 0 := by
    by_cases hz : z ∈ tsupport ψ
    · exact (hC z hz).trans (le_max_left _ _)
    · simp [image_eq_zero_of_notMem_tsupport hz]
  let f := BoundedContinuousFunction.ofNormedAddCommGroup ψ hψ.continuous _ hb
  let ε (n : ℕ) := (1/2:ℝ)^n
  have hp (n : ℕ) : 0 < ε n := pow_pos (by norm_num) _
  have hc : Tendsto ε atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hc' : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc, Eventually.of_forall hp⟩
  have hleft := (tendsto_smoothLog_test (continuous_test_laplacian hψ)
    (compactSupport_test_laplacian hψ hK)).comp hc'
  have hright := logLaplacianKernel_tendsto f hp hc
  apply tendsto_nhds_unique hleft
  apply hright.congr
  intro n
  exact (integral_smoothLog_laplacian (hp n) hψ hK).symm

theorem laplacian_translate_test (ψ : ℂ → ℝ) (b z : ℂ) :
    (Δ (fun w : ℂ => ψ (w+b))) z = (Δ ψ) (z+b) := by
  simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_comp_add_right]

theorem integral_log_laplacian_pole {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hK : HasCompactSupport ψ) (b : ℂ) :
    (∫ z : ℂ, log ‖z-b‖ * (Δ ψ) z) = 2*π*ψ b := by
  have ht : ContDiff ℝ 2 (fun z : ℂ => ψ (z+b)) :=
    hψ.comp (contDiff_id.add contDiff_const)
  have hk : HasCompactSupport (fun z : ℂ => ψ (z+b)) := hK.comp_homeomorph (Homeomorph.addRight b)
  have h := integral_log_laplacian_pole_zero ht hk
  simp only [laplacian_translate_test, zero_add] at h
  calc _ = ∫ w : ℂ, log ‖w+b-b‖ * (Δ ψ) (w+b) :=
              (integral_add_right_eq_self (fun z : ℂ => log ‖z-b‖ * (Δ ψ) z) b).symm
    _ = _ := by simpa using h

end SphericalLogEnergy.PlanarLogPole

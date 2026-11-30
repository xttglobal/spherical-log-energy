/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReferenceConstant
import PlanarLogPole
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Weak Poisson equation of the triangular-lattice reference potential for planar area. -/

noncomputable section
open Real Function Filter Set MeasureTheory Metric InnerProductSpace
open scoped Topology Laplacian
namespace SphericalLogEnergy.Triangular
open SphericalLogEnergy.PlanarLogPole

theorem thetaRatio_shift_real (z : ℂ) : thetaRatio (z + spacing) = -thetaRatio z := by
  let k : ℂ := ((π / spacing : ℝ) : ℂ)
  let t : ℂ := ((2 * π / spacing : ℝ) : ℂ) * Complex.I
  let u : ℂ := (-((2 * π / spacing : ℝ) : ℂ)) * Complex.I
  have hs : (spacing : ℂ) ≠ 0 := by exact_mod_cast (show spacing ≠ 0 by unfold spacing; positivity)
  have hk : k * spacing = π := by dsimp [k]; push_cast; field_simp
  have ht : t * spacing = 2 * π * Complex.I := by dsimp [t]; push_cast; field_simp
  have hu : u * spacing = -(2 * π * Complex.I) := by
    rw [show u = -t by simp [u,t], neg_mul, ht]
  change Complex.sin (k * (z + spacing)) * (2 * Periodic.qParam 24 tau ^ 2 *
      twist (Complex.exp (t * (z + spacing))) * twist (Complex.exp (u * (z + spacing)))) =
    -(Complex.sin (k*z) * (2 * Periodic.qParam 24 tau ^ 2 *
      twist (Complex.exp (t*z)) * twist (Complex.exp (u*z))))
  simp [mul_add, hk, ht, hu, Complex.exp_add, Complex.exp_neg, Complex.sin_add,
    ← Complex.ofReal_sin, ← Complex.ofReal_cos]

private def simpleAt (z : ℂ) := thetaRatio z = 0 ∧ deriv thetaRatio z ≠ 0

private theorem simpleAt_period {p : ℂ} {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hF₀ : ∀ z, F z ≠ 0) (h : ∀ z, thetaRatio (z+p) = F z * thetaRatio z) :
    Periodic simpleAt p := by
  intro z
  apply propext
  have hd : deriv thetaRatio (z+p) = deriv F z * thetaRatio z + F z * deriv thetaRatio z := by
    have h₁ := ((thetaRatio_differentiable (z+p)).hasDerivAt.comp z
      ((hasDerivAt_id z).add_const p))
    have h₂ := (hF z).hasDerivAt.mul (thetaRatio_differentiable z).hasDerivAt
    change HasDerivAt (fun w : ℂ ↦ thetaRatio (w+p)) _ z at h₁
    rw [funext h] at h₁
    simpa using h₁.unique h₂
  by_cases hz : thetaRatio z = 0 <;> simp [simpleAt, h, hz, hd, hF₀ z]

/-- Every site of the unit-covolume lattice is a simple zero of the theta product. -/
theorem thetaRatio_deriv_ne_zero {z : ℂ} (hz : z ∈ lattice) : deriv thetaRatio z ≠ 0 := by
  have hr : Periodic simpleAt (spacing:ℂ) :=
    simpleAt_period (differentiable_const (-1)) (by simp) (by simpa using thetaRatio_shift_real)
  let F (w : ℂ) := -Complex.exp (-((π:ℂ)*tau*Complex.I)) *
    (Complex.exp (2*((((π / spacing : ℝ) : ℂ)*w)*Complex.I)))⁻¹
  have ht : Periodic simpleAt ((spacing:ℂ)*tau) :=
    simpleAt_period (F := F) (by dsimp [F]; fun_prop (disch := simp))
      (by intro w; simp [F]) thetaRatio_shift_tau
  have hs : 0 < spacing := by unfold spacing; positivity
  have he : ModularForm.eta tau ≠ 0 :=
    ModularForm.eta_ne_zero (show 0 < sqrt 3 / 2 by positivity)
  have h₀ : simpleAt 0 := ⟨by simp [thetaRatio], by
    rw [thetaRatio_hasDerivAt.deriv]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (pow_ne_zero _ he)⟩
  obtain ⟨k,m,rfl⟩ := hz
  have hper := ((hr.zsmul k).add_period (ht.zsmul m)) 0
  have harg : (spacing:ℂ)*((k:ℂ)+(m:ℂ)*tau) =
      0 + (k • (spacing:ℂ) + m • ((spacing:ℂ)*tau)) := by simp [zsmul_eq_mul]; ring
  exact (show simpleAt _ from harg.symm ▸ (hper.mpr h₀)).2

private theorem analytic_theta (z : ℂ) : AnalyticAt ℂ thetaRatio z :=
  Complex.analyticOnNhd_univ_iff_differentiable.mpr thetaRatio_differentiable z (mem_univ _)

open scoped Classical in
theorem thetaRatio_order (z : ℂ) :
    analyticOrderAt thetaRatio z = if z ∈ lattice then 1 else 0 := by
  split_ifs with hz
  · exact (analytic_theta z).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
      ((thetaRatio_zero_iff z).mpr hz) (thetaRatio_deriv_ne_zero hz)
  · exact analyticOrderAt_eq_zero.mpr (.inr ((thetaRatio_zero_iff z).not.mpr hz))

private theorem laplacian_zero_outside {ψ : ℂ → ℝ} {z : ℂ} (hz : z ∉ tsupport ψ) :
    (Δ ψ) z = 0 := by
  have h : ψ =ᶠ[𝓝 z] (fun _ ↦ 0) := notMem_tsupport_iff_eventuallyEq.mp hz
  simpa using (laplacian_congr_nhds h).self_of_nhds

private theorem harmonic_extension {r : ℝ} (hr : 0 < r) {H : ℂ → ℝ}
    (hH : ∀ z ∈ closedBall 0 (r+1), HarmonicAt H z) :
    ∃ F : ℂ → ℝ, ContDiff ℝ 2 F ∧ ∀ z ∈ ball 0 r, F =ᶠ[𝓝 z] H := by
  let χ : ContDiffBump (0:ℂ) := ⟨r, r+1, hr, by linarith⟩
  refine ⟨fun z ↦ χ z * H z, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro z
    by_cases h : z ∈ closedBall 0 (r+1)
    · exact χ.contDiffAt.mul (hH z h).1
    · have hz : z ∉ tsupport (χ : ℂ → ℝ) := by simpa [χ.tsupport_eq] using h
      have hp : (fun w ↦ χ w * H w) =ᶠ[𝓝 z] (fun _ ↦ 0) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with w hw
        simp [show χ w = 0 from hw]
      exact contDiffAt_const.congr_of_eventuallyEq hp
  · intro z hz
    filter_upwards [χ.eventuallyEq_one_of_mem_ball hz] with w hw
    simp [show χ w = 1 from hw]

private theorem harmonic_test {ψ H : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ) (hK : HasCompactSupport ψ)
    {r : ℝ} (hr : 0 < r) (hs : tsupport ψ ⊆ ball 0 r)
    (hH : ∀ z ∈ closedBall 0 (r+1), HarmonicAt H z) :
    Integrable (fun z ↦ H z * (Δ ψ) z) ∧ (∫ z, H z * (Δ ψ) z) = 0 := by
  obtain ⟨F, hF, he⟩ := harmonic_extension hr hH
  have eq₁ : (fun z ↦ H z * (Δ ψ) z) = (fun z ↦ F z * (Δ ψ) z) := by
    funext z
    by_cases hz : z ∈ tsupport ψ
    · rw [(he z (hs hz)).self_of_nhds]
    · simp [laplacian_zero_outside hz]
  rw [eq₁]
  refine ⟨(hF.continuous.mul (continuous_test_laplacian hψ)).integrable_of_hasCompactSupport
      (compactSupport_test_laplacian hψ hK).mul_left, ?_⟩
  rw [integral_mul_laplacian hF hψ hK]
  apply integral_eq_zero_of_ae
  apply Eventually.of_forall
  intro z
  by_cases hz : z ∈ tsupport ψ
  · have hz' := hs hz
    have hL := (laplacian_congr_nhds (he z hz')).self_of_nhds
    have hzero := (hH z (ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by linarith : r ≤ r+1)) hz')).2.self_of_nhds
    change ψ z * (Δ F) z = 0
    rw [hL, hzero]
    exact mul_zero _
  · simp [image_eq_zero_of_notMem_tsupport hz]

private theorem thetaRatio_divisor (U : Set ℂ) (z : ℂ) :
    MeromorphicOn.divisor thetaRatio U z = (U ∩ lattice).indicator (fun _ ↦ (1:ℤ)) z := by
  classical
  by_cases hu : z ∈ U
  · have ha : AnalyticOnNhd ℂ thetaRatio U := fun w _ ↦ analytic_theta w
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply ha hu, thetaRatio_order]
    by_cases h : z ∈ lattice <;> simp [hu,h]
  · simp [hu]

/-- Only finitely many sites of the triangular lattice lie in any compact set. -/
theorem finite_lattice_inter {K : Set ℂ} (hK : IsCompact K) : (K ∩ lattice).Finite := by
  classical
  have he : (MeromorphicOn.divisor thetaRatio K).support = K ∩ lattice := by
    ext z
    simp [Function.mem_support, thetaRatio_divisor]
  exact he ▸ (MeromorphicOn.divisor thetaRatio K).finiteSupport hK

/-- A compactly supported test function contributes at only finitely many lattice sites. -/
theorem finite_lattice_test_support {ψ : ℂ → ℝ} (hK : HasCompactSupport ψ) :
    (support (lattice.indicator ψ)).Finite := by
  classical
  apply (finite_lattice_inter hK).subset
  intro p hp
  by_cases hl : p ∈ lattice
  · exact ⟨subset_tsupport _ (by simpa [Function.mem_support, hl] using hp), hl⟩
  · simp [Function.mem_support, hl] at hp

theorem lattice_countable : lattice.Countable := by
  refine (countable_range (fun a : ℤ × ℤ ↦ (spacing:ℂ) * (a.1 + (a.2:ℂ) * tau))).mono ?_
  rintro z ⟨k,m,rfl⟩
  exact ⟨(k,m),rfl⟩

open scoped Classical in
/-- Assign the same value at each pole of the theta potential. -/
def patchedPotential (z : ℂ) := if z ∈ lattice then 0 else thetaPotential z

theorem patchedPotential_period {p : ℂ} (hp : p ∈ lattice) : Periodic patchedPotential p := by
  classical
  have hr : Periodic patchedPotential (spacing:ℂ) := by
    intro z
    have h : z + spacing ∈ lattice ↔ z ∈ lattice := by
      rw [← thetaRatio_zero_iff, ← thetaRatio_zero_iff, thetaRatio_shift_real]
      simp
    simp only [patchedPotential, h, thetaPotential_periodic z]
  have ht : Periodic patchedPotential ((spacing:ℂ)*tau) := by
    intro z
    have h : z + (spacing:ℂ)*tau ∈ lattice ↔ z ∈ lattice := by
      rw [← thetaRatio_zero_iff, ← thetaRatio_zero_iff, thetaRatio_shift_tau]
      simp
    by_cases hz : z ∈ lattice
    · simp [patchedPotential,h,hz]
    · simp [patchedPotential,h,hz,thetaPotential_shift_tau ((thetaRatio_zero_iff z).not.mpr hz)]
  obtain ⟨k,m,rfl⟩ := hp
  have he : (spacing:ℂ)*((k:ℂ)+(m:ℂ)*tau) =
      k • (spacing:ℂ) + m • ((spacing:ℂ)*tau) := by simp [zsmul_eq_mul]; ring
  rw [he]
  exact (hr.zsmul k).add_period (ht.zsmul m)

/-- The potential has every lattice period as a locally integrable function. Values assigned
to the logarithm at individual poles do not affect this assertion. -/
theorem thetaPotential_ae_period {p : ℂ} (hp : p ∈ lattice) :
    (fun z ↦ thetaPotential (z+p)) =ᵐ[volume] thetaPotential := by
  classical
  have h₁ : ∀ᵐ z : ℂ, z ∉ lattice := compl_mem_ae_iff.mpr (lattice_countable.measure_zero _)
  have h₂ : ∀ᵐ z : ℂ, z+p ∉ lattice :=
    compl_mem_ae_iff.mpr ((lattice_countable.preimage (add_left_injective p)).measure_zero _)
  filter_upwards [h₁,h₂] with z h₁ h₂
  simpa [patchedPotential,h₁,h₂] using patchedPotential_period hp z

private theorem log_theta_test {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ) (hK : HasCompactSupport ψ) :
    Integrable (fun z ↦ log ‖thetaRatio z‖ * (Δ ψ) z) ∧
    (∫ z, log ‖thetaRatio z‖ * (Δ ψ) z) = 2*π * ∑ᶠ p, lattice.indicator ψ p := by
  classical
  obtain ⟨r, hr, hs⟩ := hK.isBounded.subset_ball_lt 0 0
  let K := closedBall (0 : ℂ) (r+1)
  let D := MeromorphicOn.divisor thetaRatio K
  let S := (finite_lattice_inter (isCompact_closedBall (0:ℂ) (r+1))).toFinset
  have hS (p : ℂ) : p ∈ S ↔ p ∈ K ∧ p ∈ lattice := by simp [S,K]
  have hD (p : ℂ) : D p = if p ∈ S then 1 else 0 := by
    rw [thetaRatio_divisor]
    by_cases h : p ∈ K ∩ lattice <;> simp_all [indicator, mem_inter_iff]
  have h₁ : MeromorphicOn thetaRatio K := fun z _ ↦ (analytic_theta z).meromorphicAt
  have h₂ (z : K) : meromorphicOrderAt thetaRatio z ≠ ⊤ := by
    rw [(analytic_theta z).meromorphicOrderAt_eq, thetaRatio_order]
    split_ifs <;> simp
  obtain ⟨g, ha, hn, hg⟩ := h₁.extract_zeros_poles h₂ (D.finiteSupport (isCompact_closedBall ..))
  have hlog := MeromorphicOn.extract_zeros_poles_log hn hg
  have heq : (∑ᶠ u, (D u * log ‖· - u‖)) = ∑ u ∈ S, (fun z : ℂ ↦ log ‖z-u‖) := by
    rw [finsum_eq_sum_of_support_subset (s := S)]
    · apply Finset.sum_congr rfl
      intro u hu
      simp [hD u,hu]
    · intro u hu
      by_contra hc
      change u ∉ S at hc
      exact hu (by funext z; simp [hD u,hc])
  change (fun z ↦ log ‖thetaRatio z‖) =ᶠ[codiscreteWithin K]
    (∑ᶠ u, (D u * log ‖· - u‖)) + (fun z ↦ log ‖g z‖) at hlog
  rw [heq] at hlog
  have hmeas : MeasurableSet K := measurableSet_closedBall
  have hglob := (ae_restrict_iff' (μ := volume) hmeas).mp (ae_restrict_le_codiscreteWithin hmeas hlog)
  have hH (z : ℂ) (hz : z ∈ K) : HarmonicAt (fun w ↦ log ‖g w‖) z :=
    (ha z hz).harmonicAt_log_norm (hn ⟨z,hz⟩)
  obtain ⟨hHi, hHz⟩ := harmonic_test hψ hK hr hs hH
  let L (p z : ℂ) := log ‖z-p‖ * (Δ ψ) z
  have hi (p : ℂ) (_ : p ∈ S) : Integrable (L p) :=
    integrable_logPole_mul_test p (continuous_test_laplacian hψ) (compactSupport_test_laplacian hψ hK)
  have eqtest : (fun z ↦ log ‖thetaRatio z‖ * (Δ ψ) z) =ᵐ[volume]
      (fun z ↦ (∑ p ∈ S, L p z) + log ‖g z‖ * (Δ ψ) z) := by
    filter_upwards [hglob] with z h
    by_cases hz : z ∈ K
    · have hz' := h hz
      change log ‖thetaRatio z‖ = _ at hz'
      simp only [Pi.add_apply, Finset.sum_apply] at hz'
      simp [hz', add_mul, Finset.sum_mul, L]
    · have ht : z ∉ tsupport ψ := fun hz' ↦ hz <| ball_subset_closedBall.trans
          (closedBall_subset_closedBall (by linarith : r ≤ r+1)) (hs hz')
      simp [L,laplacian_zero_outside ht]
  have hsum : (∑ᶠ p, lattice.indicator ψ p) = ∑ p ∈ S, ψ p := by
    rw [finsum_eq_sum_of_support_subset (s := S)]
    · exact Finset.sum_congr rfl fun p hp ↦ indicator_of_mem ((hS p).mp hp).2 ψ
    · intro p hp
      have ha := Function.mem_support.mp hp
      by_cases hl : p ∈ lattice
      · have ht : p ∈ tsupport ψ := subset_tsupport _ (by simpa [hl] using ha)
        exact (hS p).mpr ⟨ball_subset_closedBall.trans
          (closedBall_subset_closedBall (by linarith : r ≤ r+1)) (hs ht), hl⟩
      · simp [hl] at ha
  refine ⟨((integrable_finsetSum S hi).add hHi).congr eqtest.symm, ?_⟩
  rw [integral_congr_ae eqtest, integral_add (integrable_finsetSum S hi) hHi,
    integral_finsetSum S hi, hHz, add_zero, hsum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ integral_log_laplacian_pole hψ hK p

private def background (z : ℂ) := π * z.im^2

private theorem background_contDiff : ContDiff ℝ 2 background :=
  contDiff_const.mul (Complex.imCLM.contDiff.pow 2)

private theorem laplacian_background (z : ℂ) : (Δ background) z = 2*π := by
  have hn : ∀ᶠ w in 𝓝[≠] z, thetaRatio w ≠ 0 :=
    (analytic_theta z).eventually_eq_zero_or_eventually_ne_zero.resolve_left (by
      intro h
      have ho := analyticOrderAt_eq_top.mpr h
      rw [thetaRatio_order] at ho
      split_ifs at ho <;> simp at ho)
  have he : Δ background =ᶠ[𝓝[≠] z] (fun _ ↦ 2*π) := by
    filter_upwards [hn] with w hw
    have hz := (thetaRatio_zero_iff w).not.mp hw
    have hh := harmonic_off_lattice hz
    have e : thetaPotential = (fun w : ℂ ↦ thetaPotential w - π*w.im^2) + background := by
      funext w; simp [background]
    have hL := laplacian_off_lattice hz
    rw [e, hh.1.laplacian_add background_contDiff.contDiffAt, hh.2.self_of_nhds,
      Pi.zero_apply, zero_add] at hL
    exact hL
  exact tendsto_nhds_unique ((continuous_test_laplacian background_contDiff).continuousAt.tendsto
    |>.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr' he.symm)

private theorem thetaPotential_eq_background_sub (z : ℂ) :
    thetaPotential z = background z - log ‖thetaRatio z‖ := by
  simp only [thetaPotential, div_pow, mul_div_assoc, div_div, area_one, div_one, background]
  ring

/-- The theta formula, including its assigned values at the lattice sites, defines a
locally integrable potential with respect to ordinary planar area. -/
theorem thetaPotential_locallyIntegrable : LocallyIntegrable thetaPotential volume := by
  have hLog : LocallyIntegrable (fun w ↦ log ‖thetaRatio w‖) volume := by
    intro z
    let χ : ContDiffBump z := ⟨1, 2, by norm_num, by norm_num⟩
    let ψ (w : ℂ) := χ w * background w
    have hψ : ContDiff ℝ 2 ψ := χ.contDiff.mul background_contDiff
    have hK : HasCompactSupport ψ := χ.hasCompactSupport.mul_right
    have hi := (log_theta_test hψ hK).1.mul_const (2*π)⁻¹
    refine ⟨ball z 1, ball_mem_nhds z (by norm_num), hi.integrableOn.congr_fun ?_ measurableSet_ball⟩
    intro w hw
    have hnear : ψ =ᶠ[𝓝 w] background := by
      filter_upwards [χ.eventuallyEq_one_of_mem_ball hw] with y hy
      simp [ψ,show χ y = 1 from hy]
    have hL : (Δ ψ) w = 2*π := (laplacian_congr_nhds hnear).self_of_nhds.trans (laplacian_background w)
    change log ‖thetaRatio w‖ * (Δ ψ) w * (2*π)⁻¹ = _
    rw [hL, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  have heq : thetaPotential = background - (fun w ↦ log ‖thetaRatio w‖) :=
    funext thetaPotential_eq_background_sub
  rw [heq]
  exact background_contDiff.continuous.locallyIntegrable.sub hLog

/-- The reference potential is a distributional solution of the Poisson equation on the plane.
Every lattice point has mass `-2π`; planar area has density `2π`. Compact support makes the
lattice sum finite. -/
theorem thetaPotential_weak_poisson {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ) (hK : HasCompactSupport ψ) :
    (∫ z : ℂ, thetaPotential z * (Δ ψ) z) =
      2*π * ((∫ z : ℂ, ψ z) - ∑ᶠ p, lattice.indicator ψ p) := by
  obtain ⟨hLog, hLogEq⟩ := log_theta_test hψ hK
  have hBg : Integrable (fun z ↦ background z * (Δ ψ) z) :=
    (background_contDiff.continuous.mul (continuous_test_laplacian hψ)).integrable_of_hasCompactSupport
      (compactSupport_test_laplacian hψ hK).mul_left
  have he : (fun z ↦ thetaPotential z * (Δ ψ) z) =
      (fun z ↦ background z * (Δ ψ) z - log ‖thetaRatio z‖ * (Δ ψ) z) := by
    funext z
    rw [thetaPotential_eq_background_sub]
    ring
  rw [he, integral_sub hBg hLog, hLogEq, integral_mul_laplacian background_contDiff hψ hK]
  simp_rw [laplacian_background]
  rw [integral_mul_const]
  ring

end SphericalLogEnergy.Triangular

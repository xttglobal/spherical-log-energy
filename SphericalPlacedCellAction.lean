/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphericalPlacedComparison
import SphericalPolarAction

noncomputable section
open Set Filter Real MeasureTheory Finset
open scoped Classical Topology InnerProductSpace
namespace SphericalLogEnergy

theorem trialGradient_measurable {N : ℕ} (X : Configuration N) {G : Point → Space} (hm : Measurable G) :
    Measurable (trialGradient X G) := by
  unfold trialGradient
  exact (Finset.measurable_fun_sum _ (fun i _ => poleGradient_measurable _)).add hm

theorem trialGradient_integrableOn {N : ℕ} (p : Point) (X : Configuration N) {G : Point → Space} (hm : Measurable G)
    (hB : ∃ B : ℝ, ∀ y, ‖G y‖ ≤ B) {ε : ℝ} (hε : ε ∈ Ioc 0 π) :
    IntegrableOn (fun y => ‖trialGradient X G y‖^2) (geodesicExterior X ε) (sphereArea p) := by
  obtain ⟨B,hB⟩ := hB
  let d := 2*sin (ε/2)
  have hd : 0<d := mul_pos (by norm_num) (sin_pos_of_pos_of_lt_pi (by linarith [hε.1]) (by linarith [hε.2,pi_pos]))
  rw [geodesicExterior_eq X ⟨hε.1.le,hε.2⟩]
  apply (integrable_const (((N:ℝ)*d⁻¹+B)^2)).mono' ((trialGradient_measurable X hm).norm.pow_const 2).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := sphereArea p) (capsExterior_measurable X d)] with y hy
  have hnorm : ‖trialGradient X G y‖ ≤ (N:ℝ)*d⁻¹+B := by
    calc
      _ ≤ (∑ i, ‖poleGradient (X i) y‖) + ‖G y‖ := (norm_add_le ..).trans (add_le_add (norm_sum_le ..) le_rfl)
      _ ≤ (∑ _ : Fin N, d⁻¹)+B := add_le_add (sum_le_sum fun i _ => (poleGradient_norm_le ..).trans (inv_anti₀ hd (hy i))) (hB y)
      _ = _ := by simp
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hnorm)).mpr hnorm

/-- The true polar cell integral used in the ordered-energy comparison. The
punctured radial/angular derivatives are taken directly from the placed field. -/
def placedCellEnergy {N : ℕ} (hN : 0<N) (X : Configuration N) (ε : ℝ) :=
  ((∑ i, ∫ t in Ioi (0:ℝ) ×ˢ Ioo (-π) π,
    if polarChart (-(X i)) t.1 t.2 ∈ cellCut X i ε then t.1*polarDirichletDensity (-(X i)) (placedTrial hN X) t else 0)/(2*π))-
    (N:ℝ)*log ε⁻¹

/-- Eliminate the abstract measurable gradient from the trial lower bound:
the actual integrals of the published scalar on its cell coordinates determine
its complete finite-part energy. -/
theorem placed_polar_comparison {N : ℕ} (p : Point) (hN : 0<N) {X : Configuration N} (hx : Function.Injective X)
    (hs : Separated X (2/sqrt N)) :
    ∃ D : ℝ, Tendsto (placedCellEnergy hN X) (𝓝[>] 0) (𝓝 D) ∧
      2*N*(Sector.coreShift-log (densityScale N))-(N:ℝ)/(2*π)*(∫ y, placedTrial hN X y ∂sphereArea p)-D ≤
        orderedEnergy X-background*(N:ℝ)^2 := by
  obtain ⟨G,D,hm,hB,ht,hgrad,hlim,_,hlo⟩ := placed_trial_comparison p hN hx hs
  refine ⟨D,hlim.congr' ?_,hlo⟩
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε<π := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds pi_pos)
  filter_upwards [self_mem_nhdsWithin,hsmall] with ε he hl
  have hε : ε ∈ Ioc 0 π := ⟨he,hl.le⟩
  rw [geodesicExcisedEnergy,placedCellEnergy,spherical_polar_excision p hN hx ⟨hε.1.le,hε.2⟩
    (trialGradient_measurable X hm) hgrad ht (trialGradient_integrableOn p X hm hB hε)]

end SphericalLogEnergy

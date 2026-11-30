/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphericalPlacedComparison
import SphericalPolarGradient
import SphericalTrialCut

noncomputable section
open Real MeasureTheory Set Filter Finset
open scoped Topology Classical
namespace SphericalLogEnergy
open Sector

/-- The complement of a clipped nearest-site cell at a point of that cell is
in the open exterior of every site's clipping cap. -/
theorem outside_all_clips {N : ℕ} (X : Configuration N) {i : Fin N} {y : Point}
    (hi : y ∈ voronoiCell X i) {ρ R : ℝ} (hc : y ∉ sphericalClip (X i) ρ R) :
    ∀ j, y ∉ sphericalClip (X j) ρ R := by
  intro j hj
  apply hc
  have hsq := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr (hi j)
  change 1/gnomonicFactor ρ R≤1-dist y (X j)^2/2 at hj
  change 1/gnomonicFactor ρ R≤1-dist y (X i)^2/2
  linarith

theorem placedTrial_zero_neighborhood {N : ℕ} (hN : 0<N) (X : Configuration N) {i : Fin N} {y : Point}
    (hi : y ∈ voronoiCell X i) (hc : y ∉ sphericalClip (X i) (densityScale N) clipRadius) :
    placedTrial hN X =ᶠ[𝓝 y] (fun _ => 0) := by
  have h := outside_all_clips X hi hc
  have he : ∀ᶠ z in 𝓝 y, ∀ j, z ∉ sphericalClip (X j) (densityScale N) clipRadius :=
    Filter.eventually_all.mpr fun j => (sphericalClip_closed ..).isOpen_compl.mem_nhds (h j)
  filter_upwards [he] with z hz
  exact if_neg (hz (nearestIndex hN X z))

theorem placed_exterior_polar_derivatives {N : ℕ} (hN : 0<N) (X : Configuration N) (i : Fin N) (s θ : ℝ)
    (hi : polarChart (-(X i)) s θ ∈ voronoiCell X i)
    (hc : polarChart (-(X i)) s θ ∉ sphericalClip (X i) (densityScale N) clipRadius) :
    deriv (fun v => placedTrial hN X (polarChart (-(X i)) v θ)) s=0 ∧
    deriv (fun v => placedTrial hN X (polarChart (-(X i)) s v)) θ=0 := by
  have hc₁ : Continuous (fun v : ℝ => polarChart (-(X i)) v θ) :=
    (chartPoint_lipschitz _).continuous.comp (continuous_id.smul continuous_const)
  have hc₂ : Continuous (fun v : ℝ => polarChart (-(X i)) s v) :=
    (chartPoint_lipschitz _).continuous.comp ((continuous_iff_continuousAt.mpr fun t => (meridianUnit_hasDerivAt t).continuousAt).const_smul s)
  have h := placedTrial_zero_neighborhood hN X hi hc
  exact ⟨(h.comp_tendsto (hc₁.tendsto s)).deriv_eq.trans (deriv_const ..),
    (h.comp_tendsto (hc₂.tendsto θ)).deriv_eq.trans (deriv_const ..)⟩

theorem placedTrial_measurable {N : ℕ} (hN : 0<N) {X : Configuration N} (hx : Function.Injective X)
    (hs : Separated X (2/sqrt N)) : Measurable (placedTrial hN X) := by
  obtain ⟨K,hK⟩ := placedCorrection_lipschitz hN hx hs
  have hm : Measurable (trialPotential X (placedCorrection hN X)) := by
    unfold trialPotential configurationPotential
    exact (Finset.measurable_fun_sum _ (fun i _ => (((continuous_id.dist continuous_const).measurable.log).neg))).add hK.continuous.measurable
  apply hm.measurable_of_countable_ne
  apply (Set.countable_range X).mono
  intro y hy
  by_contra hn
  exact hy (placedTrial_off_poles hN X fun i he => hn ⟨i,he.symm⟩)

theorem placedTrial_integrable {N : ℕ} (p : Point) (hN : 0<N) {X : Configuration N} (hx : Function.Injective X)
    (hs : Separated X (2/sqrt N)) : Integrable (placedTrial hN X) (sphereArea p) := by
  obtain ⟨K,hK⟩ := placedCorrection_lipschitz hN hx hs
  have hc := hK.continuous
  obtain ⟨M,hM⟩ := (isCompact_range hc.norm).bddAbove
  have hi : Integrable (placedCorrection hN X) (sphereArea p) :=
    (integrable_const M).mono' hc.aestronglyMeasurable (.of_forall fun y => hM (mem_range_self y))
  have hcfg : Integrable (configurationPotential X) (sphereArea p) :=
    integrable_finsetSum _ (fun i _ => sphere_log_integrable p (X i))
  apply (hcfg.add hi).congr
  exact (ae_all_iff.mpr (fun i => sphereArea_ae_ne p (X i))).mono (fun _ h => placedTrial_off_poles hN X h)

/-- The full physical mass of the trial is the sum of its polar mass integrals
over the clipped Voronoi cells with the spherical area density. -/
theorem placed_mass_cell_integrals {N : ℕ} (p : Point) (hN : 0<N) {X : Configuration N} (hx : Function.Injective X)
    (hs : Separated X (2/sqrt N)) :
    (∫ y, placedTrial hN X y ∂sphereArea p) =
      ∑ i, ∫ t in Ioi (0:ℝ) ×ˢ Ioo (-π) π,
        if polarChart (-(X i)) t.1 t.2 ∈ voronoiCell X i ∩ sphericalClip (X i) (densityScale N) clipRadius
        then t.1*(chartAreaDensity (t.1 • meridianUnit t.2)*placedTrial hN X (polarChart (-(X i)) t.1 t.2)) else 0 := by
  let f := placedTrial hN X
  rw [integral_spherical_cells p hN hx (placedTrial_integrable p hN hx hs)]
  apply Finset.sum_congr rfl
  intro i _
  let V := voronoiCell X i
  let U := V ∩ sphericalClip (X i) (densityScale N) clipRadius
  have hmV := (voronoiCell_closed X i).measurableSet
  have hmU : MeasurableSet U := hmV.inter (sphericalClip_closed ..).measurableSet
  have he : V.indicator f=U.indicator f := by
    funext y
    by_cases hv : y ∈ V
    · by_cases hu : y ∈ sphericalClip (X i) (densityScale N) clipRadius
      · simp only [indicator_of_mem hv,indicator_of_mem (show y ∈ U from ⟨hv,hu⟩)]
      · rw [indicator_of_mem hv,indicator_of_notMem (fun h => hu h.2)]
        exact (placedTrial_zero_neighborhood hN X hv hu).self_of_nhds
    · rw [indicator_of_notMem hv,indicator_of_notMem (fun h => hv h.1)]
  change (∫ y in V, f y ∂sphereArea p)=_
  rw [←integral_indicator hmV,he,spherical_polar_integral p (-(X i)) ((placedTrial_measurable hN hx hs).indicator hmU)]
  apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
  intro t _
  by_cases h : polarChart (-(X i)) t.1 t.2 ∈ U <;> simp [h,U,V] at h ⊢ <;> simp [h,f]

end SphericalLogEnergy

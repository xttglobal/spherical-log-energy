/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphericalCrossInteraction
import SphericalBoundaryTrace

noncomputable section
open MeasureTheory Set Filter Metric Real
open scoped Topology InnerProductSpace
namespace SphericalLogEnergy

/-- Remove the open caps of physical chord radius ε around all sites. -/
def capsExterior {N : ℕ} (X : Configuration N) (ε : ℝ) : Set Point :=
  {y | ∀ i, ε ≤ dist y (X i)}

theorem capsExterior_measurable {N : ℕ} (X : Configuration N) (ε : ℝ) :
    MeasurableSet (capsExterior X ε) := by
  change MeasurableSet {y | ∀ i, ε ≤ dist y (X i)}
  rw [Set.setOf_forall]
  exact MeasurableSet.iInter (f := fun i => {y : Point | ε ≤ dist y (X i)})
    (fun i => measurableSet_le measurable_const (continuous_id.dist continuous_const).measurable)

private theorem eventually_mem_exterior {N : ℕ} (X : Configuration N) {y : Point} (hy : ∀ i, y ≠ X i) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), y ∈ capsExterior X ε := by
  apply eventually_all.mpr
  intro i
  have h : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < dist y (X i) := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (dist_pos.mpr (hy i)))
  exact h.mono fun _ h => h.le

theorem integral_capsExterior_tendsto {N : ℕ} (p : Point) (X : Configuration N)
    {f : Point → ℝ} (hf : Integrable f (sphereArea p)) :
    Tendsto (fun ε => ∫ y in capsExterior X ε, f y ∂sphereArea p) (𝓝[>] 0) (𝓝 (∫ y, f y ∂sphereArea p)) := by
  simp_rw [← integral_indicator (capsExterior_measurable X _)]
  apply tendsto_integral_filter_of_dominated_convergence (fun y => ‖f y‖)
    (.of_forall fun ε => hf.aestronglyMeasurable.indicator (capsExterior_measurable X ε))
    (.of_forall fun ε => .of_forall fun y => by
      by_cases h : y ∈ capsExterior X ε <;> simp [h]) hf.norm
  filter_upwards [ae_all_iff.mpr fun i => sphereArea_ae_ne p (X i)] with y hy
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_mem_exterior X hy] with ε he
  simp [he]

private theorem finite_sep {N : ℕ} {X : Configuration N} (hi : Function.Injective X) :
    ∃ δ : ℝ, 0<δ ∧ ∀ i j, i≠j → δ<dist (X i) (X j)/2 := by
  have h : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i j, i≠j → δ<dist (X i) (X j)/2 := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases he : i=j
    · exact .of_forall (by simp [he])
    · have ht : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ < dist (X i) (X j)/2 :=
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos (dist_pos.mpr (hi.ne he))))
      exact ht.mono fun _ h _ => h
  have h0 : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0<δ := self_mem_nhdsWithin
  exact (h0.and h).exists

theorem exterior_self_integrable {N : ℕ} (p : Point) (X : Configuration N) (i : Fin N)
    {ε : ℝ} (he : 0<ε) : IntegrableOn (fun y => ‖poleGradient (X i) y‖^2) (capsExterior X ε) (sphereArea p) := by
  apply (integrable_const (ε⁻¹^2)).mono' ((poleGradient_measurable _).norm.pow_const 2).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (capsExterior_measurable X ε)] with y hy
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact (sq_le_sq₀ (norm_nonneg _) (inv_nonneg.mpr he.le)).mpr
    ((poleGradient_norm_le ..).trans (inv_anti₀ he (hy i)))

/-- A site's self-energy has the same finite part when all other caps are also
removed. Their contribution vanishes because their centers are separated. -/
theorem exterior_self_renormalized {N : ℕ} (p : Point) {X : Configuration N} (hi : Function.Injective X)
    (i : Fin N) :
    Tendsto (fun ε : ℝ => (∫ y in capsExterior X ε, ‖poleGradient (X i) y‖^2 ∂sphereArea p)/(2*π) - log ε⁻¹)
      (𝓝[>] 0) (𝓝 (-background)) := by
  obtain ⟨δ,hδ,sep⟩ := finite_sep hi
  let u (y : Point) := ‖poleGradient (X i) y‖^2
  let T (ε : ℝ) := {y : Point | ε ≤ dist y (X i)} \ capsExterior X ε
  have hm (ε : ℝ) : MeasurableSet (T ε) :=
    (measurableSet_le measurable_const (continuous_id.dist continuous_const).measurable).diff (capsExterior_measurable X ε)
  have hbound {ε : ℝ} (he : ε < δ) (y : Point) : ‖(T ε).indicator u y‖ ≤ δ⁻¹^2 := by
    by_cases hy : y ∈ T ε
    · obtain ⟨h1,h2⟩ := hy
      change ¬∀ j, ε ≤ dist y (X j) at h2
      push_neg at h2
      obtain ⟨j,hj⟩ := h2
      have ne : i≠j := by rintro rfl; exact (not_lt_of_ge h1) hj
      have ht := dist_triangle (X i) y (X j)
      rw [dist_comm (X i) y] at ht
      have hd : δ ≤ dist y (X i) := by linarith [sep i j ne]
      rw [Set.indicator_of_mem (show y ∈ T ε from ⟨h1,by intro h; exact (not_lt_of_ge (h j)) hj⟩),Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg _ : 0 ≤ u y)]
      exact (sq_le_sq₀ (norm_nonneg _) (inv_nonneg.mpr hδ.le)).mpr
        ((poleGradient_norm_le ..).trans (inv_anti₀ hδ hd))
    · simp [hy,sq_nonneg]
  have hsmall : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε<δ := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)
  have h0 : Tendsto (fun ε => ∫ y, (T ε).indicator u y ∂sphereArea p) (𝓝[>] 0) (𝓝 0) := by
    conv_rhs => rw [← integral_zero (μ := sphereArea p) (G := ℝ)]
    apply tendsto_integral_filter_of_dominated_convergence (f := fun _ => (0:ℝ)) (fun _ => δ⁻¹^2)
      (.of_forall fun ε => (((poleGradient_measurable _).norm.pow_const 2).indicator (hm ε)).aestronglyMeasurable)
      (hsmall.mono fun ε he => .of_forall (hbound he)) (integrable_const _)
    filter_upwards [ae_all_iff.mpr fun j => sphereArea_ae_ne p (X j)] with y hy
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_mem_exterior X hy] with ε h
    exact (Set.indicator_of_notMem (s := T ε) (fun h' => h'.2 h) _).symm
  have ht := (spherical_self_renormalized p (X i)).sub (h0.div_const (2*π))
  simp only [zero_div,sub_zero] at ht
  apply ht.congr'
  filter_upwards [hsmall,self_mem_nhdsWithin] with ε he hε
  have hT : Integrable ((T ε).indicator u) (sphereArea p) :=
    (integrable_const _).mono' (((poleGradient_measurable _).norm.pow_const 2).indicator (hm ε)).aestronglyMeasurable
      (.of_forall (hbound he))
  have hE := (exterior_self_integrable p X i hε).integrable_indicator (capsExterior_measurable X ε)
  have eq (y : Point) : (if ε ≤ dist y (X i) then u y else 0) =
      (capsExterior X ε).indicator u y + (T ε).indicator u y := by
    by_cases h : y ∈ capsExterior X ε
    · simp [h,h i,T]
    · by_cases h' : ε ≤ dist y (X i) <;> simp [h,h',T]
  simp_rw [show (fun y => if ε ≤ dist y (X i) then ‖poleGradient (X i) y‖^2 else 0) =
      (fun y => (capsExterior X ε).indicator u y + (T ε).indicator u y) from funext eq]
  rw [integral_add hE hT,integral_indicator (capsExterior_measurable X ε)]
  ring

end SphericalLogEnergy

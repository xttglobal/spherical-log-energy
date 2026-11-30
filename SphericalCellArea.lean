/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphericalCellCoordinates
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

noncomputable section
open MeasureTheory Set Metric Real Finset Filter
open scoped InnerProductSpace Topology
namespace SphericalLogEnergy

/-- A latitude circle has zero physical area, including the great-circle case. -/
theorem sphereArea_ae_off_latitude (p x : Point) {c : ℝ} (hc : -1<c) :
    ∀ᵐ y ∂sphereArea p, siteCosine x y ≠ c := by
  rw [sphereArea_eq p (-x),sphereArea]
  apply (ae_map_iff (p := fun y => siteCosine x y ≠ c) (chartPoint_lipschitz _).continuous.measurable.aemeasurable
    ((isClosed_eq (by unfold siteCosine; fun_prop) continuous_const).measurableSet.compl)).mpr
  apply (withDensity_absolutelyContinuous _ _).ae_le
  have hzero := Measure.addHaar_sphere (volume : Measure ℂ) (0:ℂ) (sqrt ((1-c)/(1+c)))
  have h := compl_mem_ae_iff.mpr hzero
  filter_upwards [h] with z hz
  intro he
  rw [siteCosine_chart,div_eq_iff (by positivity)] at he
  have hn : ‖z‖^2 = (1-c)/(1+c) := (eq_div_iff (by linarith : 1+c ≠ 0)).mpr (by linarith)
  apply hz
  rw [mem_sphere,dist_zero_right,←hn,Real.sqrt_sq (norm_nonneg _)]

theorem voronoiCell_closed {N : ℕ} (X : Configuration N) (i : Fin N) : IsClosed (voronoiCell X i) := by
  have he : voronoiCell X i = ⋂ j, {y : Point | dist y (X i) ≤ dist y (X j)} := by ext y; simp [voronoiCell]
  rw [he]
  exact isClosed_iInter (fun _ => isClosed_le (continuous_id.dist continuous_const) (continuous_id.dist continuous_const))

theorem sphereArea_ae_off_bisector (p : Point) {a b : Point} (hab : a ≠ b) :
    ∀ᵐ y ∂sphereArea p, dist y a ≠ dist y b := by
  let v := (a:Space)-(b:Space)
  have hv : v ≠ 0 := sub_ne_zero.mpr (fun h => hab (Subtype.ext h))
  let x : Point := ⟨‖v‖⁻¹ • v,by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
  filter_upwards [sphereArea_ae_off_latitude p x (by norm_num : (-1:ℝ)<0)] with y hy
  intro h
  have he : siteCosine a y = siteCosine b y := by simp [siteCosine,h]
  rw [siteCosine_eq_inner,siteCosine_eq_inner] at he
  apply hy
  rw [siteCosine_eq_inner]
  change ⟪(y:Space),‖v‖⁻¹ • ((a:Space)-(b:Space))⟫_ℝ = 0
  rw [real_inner_smul_right,inner_sub_right,he,sub_self,mul_zero]

theorem sphereArea_unique_cell {N : ℕ} (p : Point) (hN : 0<N) {X : Configuration N} (hx : Function.Injective X) :
    ∀ᵐ y ∂sphereArea p, ∃! i, y ∈ voronoiCell X i := by
  have h : ∀ᵐ y ∂sphereArea p, ∀ i j : Fin N, i ≠ j → dist y (X i) ≠ dist y (X j) := by
    apply ae_all_iff.mpr; intro i
    apply ae_all_iff.mpr; intro j
    by_cases ij : i = j
    · simp [ij]
    · simpa [ij] using sphereArea_ae_off_bisector p (hx.ne ij)
  filter_upwards [h] with y hy
  obtain ⟨i,hi⟩ := voronoi_covers hN X y
  refine ⟨i,hi,fun j hj => ?_⟩
  by_contra hj'
  exact hy j i hj' (le_antisymm (hj i) (hi j))

/-- Finite sum over the genuine closed nearest-site cells for the physical
spherical measure. Shared boundaries contribute exactly zero. -/
theorem integral_spherical_cells {N : ℕ} (p : Point) (hN : 0<N) {X : Configuration N} (hx : Function.Injective X)
    {f : Point → ℝ} (hf : Integrable f (sphereArea p)) :
    (∫ y, f y ∂sphereArea p) = ∑ i, ∫ y in voronoiCell X i, f y ∂sphereArea p := by
  have hm (i : Fin N) := (voronoiCell_closed X i).measurableSet
  have he : f =ᵐ[sphereArea p] fun y => ∑ i, (voronoiCell X i).indicator f y := by
    filter_upwards [sphereArea_unique_cell p hN hx] with y hy
    obtain ⟨i,hi,huni⟩ := hy
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro j _ hji
      exact indicator_of_notMem (fun hj => hji (huni j hj)) _
    · simp
  rw [integral_congr_ae he,integral_finsetSum univ (fun i _ => hf.indicator (hm i))]
  simp_rw [integral_indicator (hm _)]

end SphericalLogEnergy

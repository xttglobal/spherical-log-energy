/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphericalChartDifferentiation
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

noncomputable section
open Set Filter Metric Real AffineMap
open scoped Topology NNReal InnerProductSpace
namespace SphericalLogEnergy

/-- Finitely many closed patches can cross a line infinitely often. A
continuous induction along the line preserves the uniform Lipschitz constant. -/
theorem finite_closed_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Finite ι] (s : ι → Set E) (hc : ∀ i, IsClosed (s i)) (hcov : ⋃ i, s i = univ)
    {f : E → ℝ} {K : ℝ≥0} (hf : ∀ i, LipschitzOnWith K f (s i)) : LipschitzWith K f := by
  have hcont := (locallyFinite_of_finite s).continuous hcov hc (fun i => (hf i).continuousOn)
  have hloc (x : E) : ∀ᶠ y in 𝓝 x, dist (f y) (f x) ≤ K*dist y x := by
    have hh : ∀ᶠ y in 𝓝 x, ∀ i, y ∈ s i → x ∈ s i := by
      apply Filter.eventually_all.mpr
      intro i
      by_cases hx : x ∈ s i
      · simp [hx]
      · filter_upwards [(hc i).isOpen_compl.mem_nhds hx] with y hy hi
        exact False.elim (hy hi)
    filter_upwards [hh] with y hy
    have hm : y ∈ ⋃ i, s i := hcov ▸ mem_univ _
    obtain ⟨i,hi⟩ := mem_iUnion.mp hm
    exact (hf i).dist_le_mul _ hi _ (hy i hi)
  apply LipschitzWith.of_dist_le_mul
  intro y x
  let g (t : ℝ) := lineMap x y t
  have hg : Continuous g := by dsimp [g,lineMap_apply]; fun_prop
  let L := (K:ℝ)*dist x y
  let t := {a : ℝ | dist (f (g a)) (f x) ≤ L*a}
  have hcl : IsClosed (t ∩ Icc 0 1) := (isClosed_le ((hcont.comp hg).dist continuous_const) (continuous_const.mul continuous_id)).inter isClosed_Icc
  have hzero : 0 ∈ t := by simp [t,g]
  have ht : Icc 0 1 ⊆ t := hcl.Icc_subset_of_forall_exists_gt hzero (by
    intro a ha b hb
    have hh := hg.continuousAt.tendsto.eventually (hloc (g a))
    have hh' : ∀ᶠ c in 𝓝[>] a, dist (f (g c)) (f (g a)) ≤ K*dist (g c) (g a) := hh.filter_mono nhdsWithin_le_nhds
    obtain ⟨c,hc,hz⟩ := (hh'.and (Ioc_mem_nhdsGT hb)).exists
    refine ⟨c,?_,hz⟩
    have hd : dist (g c) (g a) = (c-a)*dist x y := by simp only [g,dist_lineMap_lineMap,Real.dist_eq,abs_of_pos (sub_pos.mpr hz.1)]
    have hax : dist (f (g a)) (f x) ≤ L*a := ha.1
    change dist (f (g c)) (f x) ≤ L*c
    apply (dist_triangle _ (f (g a)) _).trans
    rw [hd] at hc
    dsimp only [L] at *
    linarith [mul_assoc (K:ℝ) (c-a) (dist x y)])
  have h := ht (show (1:ℝ) ∈ Icc 0 1 by simp)
  simpa [t,L,g,dist_comm x y] using h

/-- Finite closed spherical patches with individual Lipschitz constants glue
in the physical chord metric. -/
theorem spherical_finite_closed_lipschitz {ι : Type*} [Finite ι] (s : ι → Set Point)
    (hc : ∀ i, IsClosed (s i)) (hcov : ⋃ i, s i = univ) {f : Point → ℝ}
    (hf : ∀ i, ∃ K, LipschitzOnWith K f (s i)) : ∃ L, LipschitzWith L f := by
  classical
  letI := Fintype.ofFinite ι
  choose K hK using hf
  let B := Finset.univ.sup K
  have hs (i : ι) : LipschitzOnWith B f (s i) := (hK i).weaken (Finset.le_sup (Finset.mem_univ i))
  have hch (p : Point) : LipschitzWith (B*2) (f ∘ chartPoint p) := by
    apply finite_closed_lipschitz (fun i => chartPoint p ⁻¹' s i) (fun i => (hc i).preimage (chartPoint_lipschitz p).continuous)
      (by simp [← preimage_iUnion,hcov])
    exact fun i => (hs i).comp (chartPoint_lipschitz p).lipschitzOnWith (fun _ h => h)
  have hl : LocallyLipschitz f := by
    intro x
    have h : ⟪((-x):Point).val,(x:Space)⟫_ℝ ≠ 1 := by norm_num [coe_neg_sphere,norm_eq_of_mem_sphere]
    obtain ⟨C,U,hU,hC⟩ := ((coordinateExtension_smooth (-x) h).of_le (by norm_num : (1:WithTop ℕ∞)≤2)).exists_lipschitzOnWith
    let V := {y : Point | (y:Space) ∈ U} ∩ ({-x}:Set Point)ᶜ
    have hx : x ≠ -x := by
      rintro hh
      rw [← hh] at h
      simpa [norm_eq_of_mem_sphere] using h
    have hV : V ∈ 𝓝 x := inter_mem (continuous_subtype_val.continuousAt.tendsto hU) (eventually_ne_nhds hx)
    refine ⟨B*2*C,V,hV,?_⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    have h₁ := (hch (-x)).dist_le_mul (coordinateExtension (-x) a) (coordinateExtension (-x) b)
    simp only [Function.comp_apply,chartPoint_coordinateExtension (-x) _ ha.2,chartPoint_coordinateExtension (-x) _ hb.2] at h₁
    apply h₁.trans
    have h₂ := hC.dist_le_mul _ ha.1 _ hb.1
    calc
      _ ≤ (↑(B*2):ℝ)*((C:ℝ)*dist (a:Space) (b:Space)) := mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = _ := by push_cast; change _ = _*dist (a:Space) (b:Space); ring
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_univ hl.locallyLipschitzOn
  exact ⟨L,lipschitzOnWith_univ.mp hL⟩

end SphericalLogEnergy

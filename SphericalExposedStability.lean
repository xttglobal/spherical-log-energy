/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphericalExposedFacets

noncomputable section
open Set Filter Metric
open scoped Topology InnerProductSpace
namespace SphericalLogEnergy

def strictExposedPair {ι : Type*} (X : ι → Space) (i j : ι) :=
  i≠j ∧ X i≠X j ∧ ∃ u : Space, ⟪u,X i⟫_ℝ=⟪u,X j⟫_ℝ ∧
    ∀ k, k≠i → k≠j → ⟪u,X k⟫_ℝ<⟪u,X i⟫_ℝ

/-- Moving a finite arrangement slightly preserves its strict exposed pairs,
including pairs from a coplanar or otherwise degenerate original configuration. -/
theorem strictExposedPair_open {ι : Type*} [Fintype ι] (i j : ι) :
    IsOpen {X : ι → Space | strictExposedPair X i j} := by
  classical
  apply isOpen_iff_mem_nhds.mpr
  rintro X ⟨hij,hX,u,he,hk⟩
  let d (Y : ι → Space) := Y i-Y j
  let n (Y : ι → Space) := u-(⟪u,d Y⟫_ℝ/‖d Y‖^2) • d Y
  have hn : d X ≠ 0 := sub_ne_zero.mpr hX
  have hd : Continuous d := (continuous_apply i).sub (continuous_apply j)
  have hncont : ContinuousAt n X := by
    exact continuousAt_const.sub (((continuousAt_const.inner hd.continuousAt).div
      (hd.continuousAt.norm.pow 2) (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))).smul hd.continuousAt)
  have heq : n X=u := by simp [n,d,inner_sub_right,he]
  have horth (Y : ι → Space) (hY : d Y≠0) : ⟪n Y,Y i⟫_ℝ=⟪n Y,Y j⟫_ℝ := by
    apply sub_eq_zero.mp
    rw [←inner_sub_right]
    change ⟪u-(⟪u,d Y⟫_ℝ/‖d Y‖^2) • d Y,d Y⟫_ℝ=0
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hY)),sub_self]
  have hne : ∀ᶠ Y in 𝓝 X, d Y ≠ 0 := hd.continuousAt.tendsto.eventually (eventually_ne_nhds hn)
  have hloc (k : ι) : ∀ᶠ Y in 𝓝 X, k≠i → k≠j → ⟪n Y,Y k⟫_ℝ<⟪n Y,Y i⟫_ℝ := by
    by_cases hki : k=i
    · simp [hki]
    by_cases hkj : k=j
    · simp [hkj]
    have hstrict := hk k hki hkj
    rw [←heq] at hstrict
    filter_upwards [(hncont.inner (continuous_apply k).continuousAt).eventually_lt (hncont.inner (continuous_apply i).continuousAt) hstrict] with Y h
    exact fun _ _ => h
  filter_upwards [hne,Filter.eventually_all.mpr hloc] with Y h hh
  exact ⟨hij,sub_ne_zero.mp h,n Y,horth Y h,hh⟩

/-- The same statement applies simultaneously to every physical adjacency. -/
theorem configuration_pairs_stable {ι : Type*} [Fintype ι] (X : ι → Space) :
    ∀ᶠ Y in 𝓝 X, ∀ i j, strictExposedPair X i j → strictExposedPair Y i j := by
  apply Filter.eventually_all.mpr
  intro i
  apply Filter.eventually_all.mpr
  intro j
  by_cases h : strictExposedPair X i j
  · have he : ∀ᶠ Y in 𝓝 X, strictExposedPair Y i j := (strictExposedPair_open i j).mem_nhds h
    exact he.mono fun _ h' _ => h'
  · simp [h]

end SphericalLogEnergy

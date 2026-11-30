/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PolyhedralGenericOffsets
import Mathlib.Topology.Algebra.Module.FiniteDimension
import PolyhedralTwoContactCount

noncomputable section
open Set Finset Filter Module
open scoped Classical Topology
namespace SphericalLogEnergy

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]

def normalizedSupportPair (A : ι → E →ₗ[ℝ] ℝ) (i j : ι) :=
  i≠j ∧ A i≠A j ∧ ∃ n : E, A i n=1 ∧ A j n=1 ∧ ∀ k, k≠i → k≠j → A k n<1

/-- A strict exposed segment remains a true two-contact segment when all the
support-plane offsets vary independently in a neighborhood of one. -/
theorem physical_pair_survives_offsets (A : ι → E →ₗ[ℝ] ℝ) {i j : ι} (h : normalizedSupportPair A i j) :
    ∀ᶠ b : ι → ℝ in 𝓝 (fun _ => 1), {i,j}∈twoContactPairs A b := by
  obtain ⟨hij,hne,n,hi,hj,hs⟩ := h
  obtain ⟨v,hv⟩ : ∃ v : E, A i v≠A j v := by
    by_contra! he
    exact hne (LinearMap.ext he)
  let w := (A i v-A j v)⁻¹ • v
  have hw : A i w-A j w=1 := by
    simp only [w,map_smul,smul_eq_mul,←mul_sub,inv_mul_cancel₀ (sub_ne_zero.mpr hv)]
  let d := w-(A j w) • n
  have hdj : A j d=0 := by simp [d,hj]
  have hdi : A i d=1 := by simpa [d,hi] using hw
  let x (b : ι → ℝ) := (b j) • n+(b i-b j) • d
  have hxi (b : ι → ℝ) : A i (x b)=b i := by simp [x,hi,hdi]
  have hxj (b : ι → ℝ) : A j (x b)=b j := by simp [x,hj,hdj]
  have xc : Continuous x := ((continuous_apply j).smul continuous_const).add (((continuous_apply i).sub (continuous_apply j)).smul continuous_const)
  have hc (k : ι) : ∀ᶠ b : ι → ℝ in 𝓝 (fun _ => 1), k≠i → k≠j → A k (x b)<b k := by
    by_cases hki : k=i
    · simp [hki]
    by_cases hkj : k=j
    · simp [hkj]
    have h₀ : A k (x (fun _ => 1)) < (fun _ : ι => (1:ℝ)) k := by simpa [x] using hs k hki hkj
    exact (((A k).continuous_of_finiteDimensional.comp xc).continuousAt.eventually_lt (continuous_apply k).continuousAt h₀).mono fun _ hh _ _ => hh
  filter_upwards [Filter.eventually_all.mpr hc] with b hb
  have hx (k : ι) : A k (x b)≤b k := by
    by_cases hki : k=i
    · exact hki ▸ (hxi b).le
    by_cases hkj : k=j
    · exact hkj ▸ (hxj b).le
    exact (hb k hki hkj).le
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,card_pair hij⟩,x b,hx,?_⟩
  ext k
  by_cases hki : k=i
  · simp [hki,hxi]
  by_cases hkj : k=j
  · simp [hkj,hxj]
  simp [hki,hkj,(hb k hki hkj).ne]

/-- A single generic offset vector preserves all of the finitely many physical
strict pairs simultaneously. -/
theorem generic_offsets_preserve_pairs (A : ι → E →ₗ[ℝ] ℝ) :
    ∃ b : ι → ℝ, allContactsIndependent A b ∧
      ∀ i j, normalizedSupportPair A i j → {i,j}∈twoContactPairs A b := by
  have h (i j : ι) : ∀ᶠ b : ι → ℝ in 𝓝 (fun _ => 1), normalizedSupportPair A i j → {i,j}∈twoContactPairs A b := by
    by_cases hh : normalizedSupportPair A i j
    · exact (physical_pair_survives_offsets A hh).mono fun _ h _ => h
    · simp [hh]
  have he := Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (h i))
  have hd := (dense_independent_contacts_global A) (fun _ => (1:ℝ))
  rw [mem_closure_iff_nhds] at hd
  obtain ⟨b,hb,hi⟩ := hd _ he
  exact ⟨b,hi,hb⟩

end SphericalLogEnergy

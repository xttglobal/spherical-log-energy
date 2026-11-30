/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PolyhedralVertexGraph
import Mathlib.Combinatorics.SimpleGraph.Finite

noncomputable section
open Set Finset Module
open scoped Classical
namespace SphericalLogEnergy

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]
variable {A : ι → E →ₗ[ℝ] ℝ} {b : ι → ℝ}

theorem vertex_contacts_determine (hE : finrank ℝ E=3) (hI : independentContacts A b)
    (x : supportVertices A b) {y : E} (h : activePlanes A b (x:E) ⊆ activePlanes A b y) : (x:E)=y := by
  apply (activeCoordinates hE hI x).injective
  ext i
  rw [activeCoordinates_apply,activeCoordinates_apply,mem_activePlanes.mp i.property,mem_activePlanes.mp (h i.property)]

theorem vertex_strict_segment (hE : finrank ℝ E=3) (hI : independentContacts A b)
    {p q : E} (hp : p ∈ halfspaceBody A b) (hq : q ∈ halfspaceBody A b) (x : supportVertices A b)
    {t : ℝ} (ht : 0<t) (ht' : t<1) (hx : (x:E)=(1-t) • p+t • q) : (x:E)=p := by
  apply vertex_contacts_determine hE hI x
  intro i hi
  apply mem_activePlanes.mpr
  have he := mem_activePlanes.mp hi
  rw [hx,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at he
  apply le_antisymm (hp i)
  by_contra! h
  nlinarith only [he,mul_pos (sub_pos.mpr ht') (sub_pos.mpr h),mul_nonneg ht.le (sub_nonneg.mpr (hq i))]

/-- A ray leaving a vertex hits at most one further vertex. -/
theorem ray_vertex_unique (hE : finrank ℝ E=3) (hI : independentContacts A b)
    {p : E} (hp : p ∈ halfspaceBody A b) {v : E} (hv : v≠0) (x y : supportVertices A b)
    {t s : ℝ} (ht : 0<t) (hs : 0<s) (hx : (x:E)=p+t • v) (hy : (y:E)=p+s • v) : x=y := by
  have hnot (x₁ x₂ : supportVertices A b) {t₁ t₂ : ℝ} (ht₁ : 0<t₁) (hlt : t₁<t₂)
      (hx₁ : (x₁:E)=p+t₁ • v) (hx₂ : (x₂:E)=p+t₂ • v) : False := by
    have ht₂ := ht₁.trans hlt
    have hfrac := div_pos ht₁ ht₂
    have hfrac' := (div_lt_one ht₂).mpr hlt
    have hrep : (x₁:E)=(1-t₁/t₂) • p + (t₁/t₂) • (x₂:E) := by
      rw [hx₁,hx₂,smul_add,smul_smul,div_mul_cancel₀ _ ht₂.ne',←add_assoc,←add_smul,sub_add_cancel,one_smul]
    have he := vertex_strict_segment hE hI hp x₂.property.1 x₁ hfrac hfrac' hrep
    rw [hx₁,add_eq_left] at he
    exact (smul_ne_zero ht₁.ne' hv) he
  rcases lt_trichotomy t s with h|he|h
  · exact (hnot x y ht h hx hy).elim
  · exact Subtype.ext (hx.trans ((he ▸ hy).symm))
  · exact (hnot y x hs h hy hx).elim

theorem supportGraph_missing_plane (hE : finrank ℝ E=3) (hI : independentContacts A b)
    {x y : supportVertices A b} (hxy : (supportGraph A b).Adj x y) :
    ∃ i ∈ activePlanes A b (x:E), i ∉ activePlanes A b (y:E) ∧
      (activePlanes A b (x:E)).erase i ⊆ activePlanes A b (y:E) := by
  classical
  let S := activePlanes A b (x:E)
  let T := activePlanes A b (y:E)
  have hnot : ¬S⊆T := fun h => hxy.1 (Subtype.ext (vertex_contacts_determine hE hI x h))
  obtain ⟨i,hi,hit⟩ := Finset.not_subset.mp hnot
  have hinc : S ∩ T ⊆ S.erase i := by
    intro j hj
    obtain ⟨hjS,hjT⟩ := mem_inter.mp hj
    exact mem_erase.mpr ⟨fun he => hit (he ▸ hjT),hjS⟩
  have heq : S ∩ T = S.erase i := Finset.eq_of_subset_of_card_le hinc (by
    rw [card_erase_of_mem hi,show S.card=3 from x.property.2]; exact hxy.2)
  refine ⟨i,hi,hit,?_⟩
  rw [←heq]
  exact inter_subset_right

/-- Two neighbors cannot leave a support vertex through the same pair of its
three active planes. Thus a generic three-dimensional support graph is at most cubic. -/
theorem neighbor_same_missing (hE : finrank ℝ E=3) (hI : independentContacts A b)
    (x y z : supportVertices A b) {i : ι} (hi : i ∈ activePlanes A b (x:E))
    (hy : i ∉ activePlanes A b (y:E)) (hz : i ∉ activePlanes A b (z:E))
    (hys : (activePlanes A b (x:E)).erase i ⊆ activePlanes A b (y:E))
    (hzs : (activePlanes A b (x:E)).erase i ⊆ activePlanes A b (z:E)) : y=z := by
  classical
  let S := activePlanes A b (x:E)
  let C := activeCoordinates hE hI x
  let ii : S := ⟨i,hi⟩
  let v : E := C.symm (Pi.single ii (-1))
  have hv (j : S) : A j v = if j=ii then -1 else 0 := by
    rw [←activeCoordinates_apply hE hI x]
    change C (C.symm _) j=_
    simp [Pi.single_apply,eq_comm]
  have hvn : v≠0 := by
    intro he
    have hh := hv ii
    simp [he] at hh
  have hrep (w : supportVertices A b) (hn : i ∉ activePlanes A b (w:E))
      (hs : S.erase i ⊆ activePlanes A b (w:E)) :
      ∃ t : ℝ, 0<t ∧ (w:E)=(x:E)+t • v := by
    refine ⟨b i-A i w,sub_pos.mpr (lt_of_le_of_ne (w.property.1 i) (fun h => hn (mem_activePlanes.mpr h))),?_⟩
    apply C.injective
    ext j
    change activeCoordinates hE hI x _ j=activeCoordinates hE hI x _ j
    simp only [activeCoordinates_apply,map_add,map_smul,smul_eq_mul,hv]
    by_cases hji : j=ii
    · subst j
      simp [ii,mem_activePlanes.mp hi]
    · have hjne : (j:ι)≠i := fun h => hji (Subtype.ext h)
      have hjw := mem_activePlanes.mp (hs (mem_erase.mpr ⟨hjne,j.property⟩))
      simp [hji,hjw,mem_activePlanes.mp j.property]
  obtain ⟨t,ht,htr⟩ := hrep y hy hys
  obtain ⟨s,hs,hsr⟩ := hrep z hz hzs
  exact ray_vertex_unique hE hI x.property.1 hvn y z ht hs htr hsr

theorem support_neighbors_at_most_three (hE : finrank ℝ E=3) (hI : independentContacts A b)
    (x : supportVertices A b) : Nat.card ((supportGraph A b).neighborSet x)≤3 := by
  classical
  haveI : Finite (supportVertices A b) := (supportVertices_finite hE hI).to_subtype
  let S := activePlanes A b (x:E)
  have hlocal (y : (supportGraph A b).neighborSet x) := supportGraph_missing_plane hE hI y.property
  choose miss hm hn hs using hlocal
  let f (y : (supportGraph A b).neighborSet x) : S := ⟨miss y,hm y⟩
  have hf : Function.Injective f := by
    intro y z he
    have heq := congrArg Subtype.val he
    change miss y=miss z at heq
    apply Subtype.ext
    exact neighbor_same_missing hE hI x y z (hm y) (hn y) (heq ▸ hn z) (hs y) (heq ▸ hs z)
  exact (Nat.card_le_card_of_injective f hf).trans_eq (by rw [Nat.card_eq_fintype_card,Fintype.card_coe]; exact x.property.2)

end SphericalLogEnergy

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PolyhedralPlaneInsertion
import PolyhedralVisibleVertices
import PolyhedralFacetCount

noncomputable section
open Set Finset Module SimpleGraph
open scoped Classical
namespace SphericalLogEnergy

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]

/-- Intersecting a bounded simple three-dimensional polyhedron with one more
generic half-space adds at most two to its total number of vertices. -/
theorem append_plane_vertex_count {A : ι → E →ₗ[ℝ] ℝ} {b : ι → ℝ} (g : E →ₗ[ℝ] ℝ) (t : ℝ)
    (hE : finrank ℝ E=3) (hI : independentContacts A b) (hB : Bornology.IsBounded (halfspaceBody A b))
    (hn : independentContacts (appendPlane A g) (appendOffset b t)) :
    Nat.card (supportVertices (appendPlane A g) (appendOffset b t)) ≤ Nat.card (supportVertices A b)+2 := by
  classical
  let V := supportVertices A b
  let W := supportVertices (appendPlane A g) (appendOffset b t)
  haveI : Finite V := (supportVertices_finite hE hI).to_subtype
  haveI : Finite W := (supportVertices_finite hE hn).to_subtype
  letI : Fintype V := Fintype.ofFinite V
  letI : Fintype W := Fintype.ofFinite W
  let S : Finset V := (univ : Finset V).filter fun (v : V) => t<g v.val
  let R := (univ : Finset V) \ S
  let G := supportGraph A b
  let C := (v : S) × ↥(G.neighborFinset v.val \ S)
  let F := ↥R ⊕ C
  let incidence (x : W) : F → Prop
    | .inl v => (x:E)=v.val.val
    | .inr ⟨y,z⟩ => g x=t ∧ ∃ c : ℝ, (x:E)=(1-c) • (y.val:E)+c • (z.val:E)
  have hx (x : W) : ∃ f, incidence x f := by
    have hle : g x≤t := x.property.1 none
    rcases hle.lt_or_eq with hl|he
    · have hc := x.property.2
      rw [activePlanes_append,if_neg hl.ne,card_map] at hc
      let v : V := ⟨x.val,fun j => x.property.1 (some j),hc⟩
      have hv : v ∈ R := mem_sdiff.mpr ⟨mem_univ _,fun h => hl.not_gt (mem_filter.mp h).2⟩
      exact ⟨.inl ⟨v,hv⟩,rfl⟩
    · obtain ⟨y,z,ha,hy,hz,c,_,heq⟩ := new_vertex_on_crossing g t hE hI hB hn x he
      have hyS : y ∈ S := mem_filter.mpr ⟨mem_univ _,hy⟩
      have hzC : z ∈ G.neighborFinset y \ S := mem_sdiff.mpr
        ⟨(G.mem_neighborFinset ..).mpr ha,fun h => hz.not_gt (mem_filter.mp h).2⟩
      exact ⟨.inr ⟨⟨y,hyS⟩,⟨z,hzC⟩⟩,he,c,heq⟩
  choose f hf using hx
  have hinj : Function.Injective f := by
    intro x x' h
    have hx := hf x
    have hx' := hf x'
    rw [←h] at hx'
    generalize he : f x=tag at hx hx'
    apply Subtype.ext
    rcases tag with v|⟨y,z⟩
    · exact hx.trans hx'.symm
    · have hzle : g z.val≤t := le_of_not_gt (fun hh => (mem_sdiff.mp z.property).2 (mem_filter.mpr ⟨mem_univ _,hh⟩))
      have hy := (mem_filter.mp y.property).2
      obtain ⟨h₁,c,hc⟩ := hx
      obtain ⟨h₂,c',hc'⟩ := hx'
      rw [hc] at h₁
      rw [hc'] at h₂
      rw [hc,hc']
      simp only [map_add,map_smul,smul_eq_mul] at h₁ h₂
      have hmul : (c-c')*(g y.val-g z.val)=0 := by linear_combination h₂-h₁
      have hcc := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr (hzle.trans_lt hy).ne'))
      rw [hcc]
  have hbound : (∑ v : S, (G.neighborFinset v.val \ S).card) ≤ S.card+2 := by
    by_cases hs : S.Nonempty
    · obtain ⟨v,hv⟩ := hs
      have hc := removed_support_connected hE hI hB g t ⟨v,(mem_filter.mp hv).2⟩
      have hsEq : (↑S : Set V) = {v : V | t<g v.val} := by ext z; simp [S]
      refine connected_cubic_cut_bound G S (hsEq ▸ hc) ?_
      intro x _
      have hn := support_neighbors_at_most_three hE hI x
      simpa only [Nat.card_eq_fintype_card,card_neighborSet_eq_degree] using hn
    · have hem : IsEmpty ↥S := ⟨fun v => hs ⟨v,v.property⟩⟩
      simp
  have hb := Fintype.card_le_of_injective f hinj
  change Fintype.card W ≤ Fintype.card (↥R ⊕ C) at hb
  simp only [Fintype.card_sum,Fintype.card_coe,C,Fintype.card_sigma] at hb
  have hr : R.card+S.card=Fintype.card V := by
    rw [←card_univ]
    exact card_sdiff_add_card_eq_card (subset_univ _)
  change Nat.card W ≤ Nat.card V+2
  simp only [Nat.card_eq_fintype_card]
  omega

end SphericalLogEnergy

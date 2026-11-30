/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PolyhedralVertexGraph

noncomputable section
open Set Finset Filter Module
open scoped Classical Topology
namespace SphericalLogEnergy

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]
variable {A : ι → E →ₗ[ℝ] ℝ} {b : ι → ℝ}

/-- The sum of active support forms uniquely exposes the chosen vertex among
all feasible points. -/
theorem support_vertex_strict_maximum (hE : finrank ℝ E=3) (hI : independentContacts A b)
    (x : supportVertices A b) :
    ∃ g : E →ₗ[ℝ] ℝ, ∀ y ∈ halfspaceBody A b, y ≠ (x:E) → g y<g x := by
  classical
  let S := activePlanes A b (x:E)
  let g := ∑ i ∈ S, A i
  refine ⟨g,?_⟩
  intro y hy hne
  have hle (i : ι) (hi : i ∈ S) : A i y≤A i x := (hy i).trans_eq (mem_activePlanes.mp hi).symm
  have hstrict : ∃ i ∈ S, A i y<A i x := by
    by_contra! h
    apply hne
    apply (activeCoordinates hE hI x).injective
    ext j
    rw [activeCoordinates_apply,activeCoordinates_apply]
    exact le_antisymm (hle j j.property) (h j j.property)
  simpa [g,LinearMap.sum_apply] using sum_lt_sum hle hstrict

/-- For a single cutting plane, the removed vertices of the original polytope
form a connected induced graph, also when their objective values tie. -/
theorem removed_support_connected (hE : finrank ℝ E=3) (hI : independentContacts A b)
    (hB : Bornology.IsBounded (halfspaceBody A b)) (g : E →ₗ[ℝ] ℝ) (t : ℝ)
    (hne : ∃ x : supportVertices A b, t<g x) :
    ((supportGraph A b).induce {x : supportVertices A b | t<g x}).Connected := by
  classical
  let V := supportVertices A b
  haveI : Finite V := (supportVertices_finite hE hI).to_subtype
  letI := Fintype.ofFinite V
  let S := univ.filter fun x : V => t<g x
  obtain ⟨v,hv⟩ := hne
  have hS : S.Nonempty := ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
  obtain ⟨m,hm,hmax⟩ := S.exists_max_image (fun x : V => g x) hS
  obtain ⟨h,hh⟩ := support_vertex_strict_maximum hE hI m
  let F (ε : ℝ) := g+ε • h
  have hcomp (x y : V) : ∀ᶠ ε in 𝓝 (0:ℝ), x ∈ S → y ∉ S → F ε y<F ε x := by
    by_cases hx : x ∈ S
    · by_cases hy : y ∈ S
      · simp [hy]
      have hlt : g y<g x := (le_of_not_gt fun hy' => hy (mem_filter.mpr ⟨mem_univ _,hy'⟩)).trans_lt (mem_filter.mp hx).2
      have ec (z : V) : Continuous (fun ε : ℝ => F ε z) := by change Continuous (fun ε : ℝ => g z+ε*h z); fun_prop
      have he : F 0 y<F 0 x := by simpa [F] using hlt
      exact (((ec y).continuousAt.eventually_lt (ec x).continuousAt he)).mono fun _ h _ _ => h
    · simp [hx]
  have allComp : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ x y : V, x ∈ S → y ∉ S → F ε y<F ε x :=
    Filter.eventually_all.mpr (fun x => Filter.eventually_all.mpr (fun y => hcomp x y))
  obtain ⟨ε,hord,hε⟩ := ((allComp.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  have hpos : 0<ε := hε
  apply improving_cut_connected (supportGraph A b) (fun x => F ε x)
  refine ⟨m,(mem_filter.mp hm).2,?_⟩
  intro x hx hxm
  have hxS : x ∈ S := mem_filter.mpr ⟨mem_univ _,hx⟩
  have himp : F ε x < F ε m := by
    have hl := hh x x.property.1 (fun hv => hxm (Subtype.ext hv))
    change g x+ε*h x<g m+ε*h m
    exact add_lt_add_of_le_of_lt (hmax x hxS) (mul_lt_mul_of_pos_left hl hpos)
  obtain ⟨y,hxy,hh⟩ := improving_support_neighbor hE hI hB x m.property.1 (F ε) himp
  have hyS : y ∈ S := by
    by_contra hy
    exact hh.not_ge (hord x y hxS hy).le
  exact ⟨y,(mem_filter.mp hyS).2,hxy,hh⟩

end SphericalLogEnergy

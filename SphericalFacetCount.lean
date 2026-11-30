/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PolyhedralTetrahedron
import SphericalTetraPerturbation
import SphericalVoronoiTrial
import ClippedFacetAdmissibility

noncomputable section
open Set Finset Filter Metric Real Module
open scoped Classical Topology InnerProductSpace
namespace SphericalLogEnergy
open Sector

def physicalFacets {N : ℕ} (X : Configuration N) (i : Fin N) := (siteSet X i (densityScale N)).filter
  fun a => 0<facetWidth (effectiveSites X i (densityScale N)) clipRadius a

private theorem physical_facet_count_on_pairs {N : ℕ} (hN : 0<N) {X : Configuration N} (hx : Function.Injective X)
    (hs : Separated X (2/sqrt N)) (P : Finset (Finset (Fin N))) (hc : ∀ T∈P, T.card=2)
    (hp : ∀ i j, strictExposedPair (fun k => (X k:Space)) i j → {i,j}∈P) :
    (∑ i, (physicalFacets X i).card) ≤ 2*P.card := by
  classical
  let r (i : Fin N) (T : Finset (Fin N)) := i∈T
  have hsite (i : Fin N) : (physicalFacets X i).card ≤ (P.bipartiteAbove r i).card := by
    have H (a : physicalFacets X i) := physical_facet_strictly_exposed hN hx hs i ((effectiveSites_finite ..).mem_toFinset.mp (mem_filter.mp a.property).1) (mem_filter.mp a.property).2
    choose j hj w hw he y hy hy' using H
    have hed (a : physicalFacets X i) : {i,j a}∈P := hp i (j a)
      ⟨(hj a).symm,fun h => (hj a).symm (hx (Subtype.ext h)),(y a:Space),hy a,hy' a⟩
    let f (a : physicalFacets X i) : P.bipartiteAbove r i := ⟨{i,j a},mem_filter.mpr ⟨hed a,mem_insert_self ..⟩⟩
    have hf : Function.Injective f := by
      intro a a' h
      have h' := congrArg Subtype.val h
      change ({i,j a}:Finset (Fin N))={i,j a'} at h'
      have hmem : j a ∈ ({i,j a'}:Finset (Fin N)) := h' ▸ mem_insert_of_mem (mem_singleton_self _)
      have hj' : j a=j a' := by simpa [(hj a)] using hmem
      have hw' : w a=w a' := (chartPoint_injective _ ) ((hw a).trans ((congrArg X hj').trans (hw a').symm))
      exact Subtype.ext ((he a).symm.trans ((congrArg (effectiveSite (densityScale N)) hw').trans (he a')))
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
  have hsum := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (univ : Finset (Fin N))) (t := P) r
  have hreverse (T : Finset (Fin N)) : (univ : Finset (Fin N)).bipartiteBelow r T=T := by ext i; simp [bipartiteBelow,r]
  calc
    _ ≤ ∑ i, (P.bipartiteAbove r i).card := sum_le_sum fun i _ => hsite i
    _ = ∑ T∈P, T.card := by simpa only [hreverse] using hsum
    _ = _ := by rw [sum_congr rfl (fun T h => hc T h),sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]

/-- The Euler bound for the actual nonempty angular facets of the clipped
spherical Voronoi cells, valid for all separated configurations including
degenerate cell junctions and sites in a common plane. -/
theorem physical_facet_count {N : ℕ} (hN : 3≤N) {X : Configuration N} (hx : Function.Injective X)
    (hs : Separated X (2/sqrt N)) :
    (∑ i, (physicalFacets X i).card)≤6*N-12 := by
  classical
  by_cases he : N=3
  · subst N
    let P := (univ : Finset (Fin 3)).powersetCard 2
    have hp (i j : Fin 3) (h : strictExposedPair (fun k => (X k:Space)) i j) : {i,j}∈P :=
      mem_powersetCard.mpr ⟨subset_univ _,card_pair h.1⟩
    have hh := physical_facet_count_on_pairs (by decide : 0<3) hx hs P (fun _ ht => (mem_powersetCard.mp ht).2) hp
    simpa [P,card_powersetCard] using hh
  have ⟨k,hk⟩ := Nat.exists_eq_add_of_le (by omega : 4≤N)
  have heq : N=k+4 := by omega
  clear hk
  subst N
  let B : Fin 4 ↪ Fin (k+4) := ⟨Fin.natAdd k,fun i j h => Fin.ext (by have e := congrArg Fin.val h; dsimp at e; omega)⟩
  let Z (i : Fin (k+4)) := (X i:Space)
  obtain ⟨Y,hpres,hy⟩ := expose_with_spanning_tetra Z B
  let Y₀ := Y ∘ B
  let o := tetraCenter Y₀
  let A (i : Fin (k+4)) := siteSupport o (Y i)
  obtain ⟨b,hi,hkeep⟩ := generic_offsets_preserve_pairs A
  have hB := support_body_bounded (A := fun j => A (B j)) (fun v hv => tetra_positive_direction (Y := Y₀) hy hv) (fun j => b (B j))
  have hfull : Bornology.IsBounded (halfspaceBody A b) := hB.subset fun _ hx j => hx (B j)
  have hdim : finrank ℝ Space=3 := finrank_euclideanSpace_fin
  have hcount := support_vertex_bound k A b hdim hi hB
  have hedge := two_contact_count hdim (fun x _ => hi x) hfull
  let P := twoContactPairs A b
  have hp (i j : Fin (k+4)) (h : strictExposedPair Z i j) : {i,j}∈P :=
    hkeep i j (exposed_pair_normalized Y B (hpres i j h))
  have hf := physical_facet_count_on_pairs (by omega : 0<k+4) hx hs P (fun _ ht => (mem_powersetCard.mp (mem_filter.mp ht).1).2) hp
  change (∑ i, (physicalFacets X i).card) ≤ 2*(twoContactPairs A b).card at hf
  omega

end SphericalLogEnergy

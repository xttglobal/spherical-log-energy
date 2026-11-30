/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PolyhedralSupportBound
import Mathlib.Combinatorics.Enumerative.DoubleCounting

noncomputable section
open Set Finset Module
open scoped Classical
namespace SphericalLogEnergy

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]

/-- Pairs of site support planes that meet along a genuine exposed line segment.
The witness has precisely the two indicated active constraints. -/
def twoContactPairs (A : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ) : Finset (Finset ι) :=
  (univ.powersetCard 2).filter fun T => ∃ x ∈ halfspaceBody A b, activePlanes A b x=T

private theorem two_contact_vertices {A : ι → E →ₗ[ℝ] ℝ} {b : ι → ℝ} (hE : finrank ℝ E=3)
    (hI : independentContacts A b) (hB : Bornology.IsBounded (halfspaceBody A b))
    {x : E} (hx : x ∈ halfspaceBody A b) (hS : (activePlanes A b x).card=2) :
    ∃ y z : supportVertices A b, y≠z ∧ activePlanes A b x ⊆ activePlanes A b (y:E) ∧
      activePlanes A b x ⊆ activePlanes A b (z:E) := by
  let S := activePlanes A b x
  let f : E →ₗ[ℝ] (S → ℝ) := LinearMap.pi (fun i => A i)
  have hd : finrank ℝ (S → ℝ)<finrank ℝ E := by
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe,hE]
    change (activePlanes A b x).card<3
    omega
  obtain ⟨v,hv,hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := f) hd)
  have hv₀ (i : ι) (h : i∈S) : A i v=0 := congrFun (LinearMap.mem_ker.mp hv) (⟨i,h⟩ : S)
  obtain ⟨y,t,ht,hy,hyS⟩ := two_contact_ray_vertex hE hI hB hx hS hvne hv₀
  obtain ⟨z,s,hs,hz,hzS⟩ := two_contact_ray_vertex hE hI hB hx hS (neg_ne_zero.mpr hvne) (fun i h => by rw [map_neg,hv₀ i h,neg_zero])
  refine ⟨y,z,?_,hyS,hzS⟩
  intro he
  have heq := congrArg Subtype.val he
  rw [hy,hz,smul_neg,←neg_smul,add_right_inj] at heq
  have hts := smul_left_injective ℝ hvne heq
  linarith

/-- Each true exposed edge has at least two incident vertices. At every
simple vertex precisely three support planes are available, and hence at most
three pairs. This proves the edge incidence bound without generic-position
assumptions on the original spherical configuration. -/
theorem two_contact_count {A : ι → E →ₗ[ℝ] ℝ} {b : ι → ℝ} (hE : finrank ℝ E=3)
    (hI : independentContacts A b) (hB : Bornology.IsBounded (halfspaceBody A b)) :
    2*(twoContactPairs A b).card ≤ 3*Nat.card (supportVertices A b) := by
  classical
  let V := supportVertices A b
  haveI : Finite V := (supportVertices_finite hE hI).to_subtype
  letI : Fintype V := Fintype.ofFinite V
  let P := twoContactPairs A b
  let r (T : Finset ι) (v : V) := T ⊆ activePlanes A b v.val
  have hl (T : Finset ι) (hT : T∈P) : 2≤((univ : Finset V).bipartiteAbove r T).card := by
    obtain ⟨hp,x,hx,hxt⟩ := mem_filter.mp hT
    have hc := (mem_powersetCard.mp hp).2
    obtain ⟨y,z,hne,hy,hz⟩ := two_contact_vertices hE hI hB hx (by rw [hxt]; exact hc)
    have hinc : {y,z} ⊆ (univ : Finset V).bipartiteAbove r T := by
      intro w hw
      rcases mem_insert.mp hw with h|h
      · subst w; exact mem_filter.mpr ⟨mem_univ _,hxt ▸ hy⟩
      · rcases mem_singleton.mp h with rfl; exact mem_filter.mpr ⟨mem_univ _,hxt ▸ hz⟩
    exact (card_pair hne).symm.trans_le (card_le_card hinc)
  have hu (v : V) (_ : v∈(univ : Finset V)) : (P.bipartiteBelow r v).card≤3 := by
    have hsub : P.bipartiteBelow r v ⊆ (activePlanes A b v.val).powersetCard 2 := by
      intro T h
      obtain ⟨ht,hr⟩ := mem_filter.mp h
      exact mem_powersetCard.mpr ⟨hr,(mem_powersetCard.mp (mem_filter.mp ht).1).2⟩
    exact (Finset.card_le_card hsub).trans_eq (by rw [card_powersetCard,v.property.2]; decide)
  have hh := card_nsmul_le_card_nsmul (R := ℕ) r hl hu
  change 2*P.card≤3*Nat.card V
  rw [Nat.card_eq_fintype_card]
  simpa only [nsmul_eq_mul,Nat.cast_id,card_univ,mul_comm 2,mul_comm 3] using hh

end SphericalLogEnergy

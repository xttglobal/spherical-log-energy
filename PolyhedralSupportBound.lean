/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PolyhedralVertexCount
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Powerset

noncomputable section
open Set Finset Module
open scoped Classical
namespace SphericalLogEnergy

variable {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def allContactsIndependent (A : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ) :=
  ∀ x : E, LinearIndependent ℝ (fun i : activePlanes A b x => A i)

theorem allContactsIndependent_restrict {A : ι → E →ₗ[ℝ] ℝ} {b : ι → ℝ} (hi : allContactsIndependent A b)
    (e : κ ↪ ι) : allContactsIndependent (A ∘ e) (b ∘ e) := by
  intro x
  let f (i : activePlanes (A ∘ e) (b ∘ e) x) : activePlanes A b x := ⟨e i,mem_activePlanes.mpr (mem_activePlanes.mp i.property : (A ∘ e) i x=(b ∘ e) i)⟩
  exact (hi x).comp f (fun i j he => Subtype.ext (e.injective (congrArg Subtype.val he)))

theorem supportVertices_reindex (A : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ) (e : κ ≃ ι) :
    supportVertices (A ∘ e) (b ∘ e) = supportVertices A b := by
  ext x
  have hb : x ∈ halfspaceBody (A ∘ e) (b ∘ e) ↔ x ∈ halfspaceBody A b :=
    ⟨fun h i => by simpa using h (e.symm i), fun h i => h (e i)⟩
  have hs : (activePlanes (A ∘ e) (b ∘ e) x).map e.toEmbedding=activePlanes A b x := by
    ext i
    simp only [mem_map,mem_activePlanes,Function.comp_apply,Equiv.toEmbedding_apply]
    exact ⟨fun ⟨j,h,hj⟩ => hj ▸ h,fun h => ⟨e.symm i,by simpa using h,e.apply_symm_apply i⟩⟩
  have hc := congrArg Finset.card hs
  rw [card_map] at hc
  exact and_congr hb (hc ▸ Iff.rfl)

private theorem four_planes_vertex_bound (A : Fin 4 → E →ₗ[ℝ] ℝ) (b : Fin 4 → ℝ)
    (hE : finrank ℝ E=3) (hi : allContactsIndependent A b) : Nat.card (supportVertices A b)≤4 := by
  let T := (univ : Finset (Fin 4)).powersetCard 3
  let f (v : supportVertices A b) : T := ⟨activePlanes A b v,mem_powersetCard.mpr ⟨subset_univ _,v.property.2⟩⟩
  have hf : Function.Injective f := by
    intro v w he
    have h := congrArg Subtype.val he
    change activePlanes A b (v:E)=activePlanes A b (w:E) at h
    exact Subtype.ext (vertex_contacts_determine hE (fun x _ => hi x) v h.subset)
  exact (Nat.card_le_card_of_injective f hf).trans_eq (by rw [Nat.card_eq_fintype_card,Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]; decide)

/-- A bounded simple support body on four base planes and k additional
planes has at most 4+2k vertices. All offset perturbations may be selected
once for the full set of planes. -/
theorem support_vertex_bound (k : ℕ) (A : Fin (k+4) → E →ₗ[ℝ] ℝ) (b : Fin (k+4) → ℝ)
    (hE : finrank ℝ E=3) (hi : allContactsIndependent A b)
    (hB : Bornology.IsBounded (halfspaceBody (fun i : Fin 4 => A (Fin.natAdd k i)) (fun i : Fin 4 => b (Fin.natAdd k i)))) :
    Nat.card (supportVertices A b)≤4+2*k := by
  induction k with
  | zero => exact four_planes_vertex_bound A b hE hi
  | succ k ih =>
    let e : Fin (k+4) ↪ Fin (k+1+4) := ⟨Fin.succ,Fin.succ_injective _⟩
    let A' := A ∘ e
    let b' := b ∘ e
    have hi' := allContactsIndependent_restrict hi e
    have heq (j : Fin 4) : e (Fin.natAdd k j)=Fin.natAdd (k+1) j := by apply Fin.ext; dsimp [e]; omega
    have hb' : Bornology.IsBounded (halfspaceBody (fun i : Fin 4 => A' (Fin.natAdd k i)) (fun i : Fin 4 => b' (Fin.natAdd k i))) := by
      simpa only [A',b',Function.comp_apply,heq] using hB
    have hbV : Bornology.IsBounded (halfspaceBody A' b') := hb'.subset fun _ hx j => hx (Fin.natAdd k j)
    have old := ih A' b' hi' hb'
    let σ := (finSuccEquiv (k+4)).symm
    have hA : A ∘ σ=appendPlane A' (A 0) := by funext j; cases j <;> rfl
    have hb : b ∘ σ=appendOffset b' (b 0) := by funext j; cases j <;> rfl
    have hnew := allContactsIndependent_restrict hi σ.toEmbedding
    change allContactsIndependent (A ∘ σ) (b ∘ σ) at hnew
    rw [hA,hb] at hnew
    have hv := supportVertices_reindex A b σ
    rw [hA,hb] at hv
    have more := append_plane_vertex_count (A 0) (b 0) hE (fun x _ => hi' x) hbV (fun x _ => hnew x)
    rw [hv] at more
    change Nat.card (supportVertices A b)≤Nat.card (supportVertices A' b')+2 at more
    omega

end SphericalLogEnergy

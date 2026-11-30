/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PolyhedralEdgePivot
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
open Set Finset Module
open scoped Classical
namespace SphericalLogEnergy

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]

def activePlanes (A : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ) (x : E) := univ.filter (fun i => A i x=b i)

@[simp] theorem mem_activePlanes {A : ι → E →ₗ[ℝ] ℝ} {b : ι → ℝ} {x : E} {i : ι} : i ∈ activePlanes A b x ↔ A i x=b i := by simp [activePlanes]

def independentContacts (A : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ) :=
  ∀ x ∈ halfspaceBody A b, LinearIndependent ℝ (fun i : activePlanes A b x => A i)

def supportVertices (A : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ) :=
  {x ∈ halfspaceBody A b | (activePlanes A b x).card=3}

def supportGraph (A : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ) : SimpleGraph (supportVertices A b) where
  Adj x y := x≠y ∧ 2≤((activePlanes A b x) ∩ (activePlanes A b y)).card
  symm := ⟨fun x y ⟨h,he⟩ => ⟨h.symm,by rw [Finset.inter_comm]; exact he⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def activeCoordinates {A : ι → E →ₗ[ℝ] ℝ} {b : ι → ℝ} (hE : finrank ℝ E=3)
    (hI : independentContacts A b) (x : supportVertices A b) : E ≃ₗ[ℝ] (activePlanes A b x → ℝ) :=
  let lind := hI (x:E) x.property.1
  let eqd : Fintype.card (activePlanes A b x)=finrank ℝ (Dual ℝ E) := by
    rw [Fintype.card_coe,Subspace.dual_finrank_eq,hE,x.property.2]
  let B := basisOfLinearIndependentOfCardEqFinrank' _ lind eqd
  (Module.evalEquiv ℝ E).trans B.dualBasis.equivFun

theorem activeCoordinates_apply {A : ι → E →ₗ[ℝ] ℝ} {b : ι → ℝ} (hE : finrank ℝ E=3)
    (hI : independentContacts A b) (x : supportVertices A b) (v : E) (i : activePlanes A b x) :
    activeCoordinates hE hI x v i = A i v := by
  simp [activeCoordinates,Module.Basis.dualBasis_equivFun]

theorem supportVertices_finite {A : ι → E →ₗ[ℝ] ℝ} {b : ι → ℝ} (hE : finrank ℝ E=3)
    (hI : independentContacts A b) : (supportVertices A b).Finite := by
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective (fun x : supportVertices A b => activePlanes A b x)
  intro x y he
  change activePlanes A b (x:E)=activePlanes A b (y:E) at he
  apply Subtype.ext
  apply (activeCoordinates hE hI x).injective
  ext j
  have hm : j.val ∈ activePlanes A b (y:E) := by rw [←he]; exact j.property
  rw [activeCoordinates_apply,activeCoordinates_apply,mem_activePlanes.mp j.property,mem_activePlanes.mp hm]

/-- A vertex whose objective is below that of a feasible point has an improving
edge. Its three active independent support forms provide the edge directions. -/
theorem improving_support_neighbor {A : ι → E →ₗ[ℝ] ℝ} {b : ι → ℝ} (hE : finrank ℝ E=3)
    (hI : independentContacts A b) (hB : Bornology.IsBounded (halfspaceBody A b))
    (x : supportVertices A b) {y : E} (hy : y ∈ halfspaceBody A b) (g : E →ₗ[ℝ] ℝ) (hxy : g x<g y) :
    ∃ x' : supportVertices A b, (supportGraph A b).Adj x x' ∧ g x<g x' := by
  classical
  let S := activePlanes A b (x:E)
  let C := activeCoordinates hE hI x
  let d (i : S) : E := C.symm (Pi.single i (-1))
  let c (i : S) := b i-A i y
  have hcoord (i j : S) : A j (d i) = if j=i then -1 else 0 := by
    rw [←activeCoordinates_apply hE hI x (d i) j]
    change C (C.symm _) j=_
    simp [Pi.single_apply,eq_comm]
  have hc (i : S) : 0≤c i := sub_nonneg.mpr (hy _)
  have he : ∑ i : S, c i • d i = y-(x:E) := by
    apply C.injective
    ext j
    change activeCoordinates hE hI x _ j=activeCoordinates hE hI x _ j
    simp only [activeCoordinates_apply,map_sum,map_smul,smul_eq_mul,map_sub,hcoord]
    simp [c,mem_activePlanes.mp j.property]
  obtain ⟨i,hi⟩ : ∃ i : S, 0<g (d i) := by
    by_contra! h
    have hh := Finset.sum_nonpos (s := univ) (fun (i : S) _ => mul_nonpos_of_nonneg_of_nonpos (hc i) (h i))
    have eq := congrArg g he
    simp only [map_sum,map_smul,smul_eq_mul,map_sub] at eq
    linarith
  have hd : d i ≠ 0 := by intro h; simp [h] at hi
  have hnon (j : ι) (hj : A j x=b j) : A j (d i)≤0 := by
    have e := hcoord i ⟨j,mem_activePlanes.mpr hj⟩
    split_ifs at e <;> linarith
  obtain ⟨t,ht,hnew,⟨j,hj,hja⟩,hkeep⟩ := halfspace_ray_exit hB x.property.1 hd hnon
  let x' := (x:E)+t • d i
  let S' := activePlanes A b x'
  have hjs : j ∉ S := fun h => hj.not_ge (hnon j (mem_activePlanes.mp h))
  have hjn : j ∈ S' := mem_activePlanes.mpr hja
  let K := S.erase i
  have hK : K ⊆ S' := by
    intro k hk
    obtain ⟨hki,hks⟩ := mem_erase.mp hk
    apply mem_activePlanes.mpr (hkeep k (mem_activePlanes.mp hks) ?_)
    have e : (⟨k,hks⟩ : S) ≠ i := fun he => hki (congrArg Subtype.val he)
    simpa only [if_neg e] using hcoord i ⟨k,hks⟩
  have hjK : j ∉ K := fun h => hjs (erase_subset _ _ h)
  have hcardK : K.card=2 := by
    rw [card_erase_of_mem i.property,show S.card=3 from x.property.2]
  have hcardS' : S'.card=3 := by
    have lower := card_le_card (insert_subset hjn hK)
    rw [card_insert_of_notMem hjK,hcardK] at lower
    have upper := (hI x' hnew).fintype_card_le_finrank
    rw [Fintype.card_coe,Subspace.dual_finrank_eq,hE] at upper
    exact le_antisymm upper lower
  let v' : supportVertices A b := ⟨x',hnew,hcardS'⟩
  have himp : g x<g v' := by
    change g (x:E)<g ((x:E)+t • d i)
    rw [map_add,map_smul,smul_eq_mul]; linarith [mul_pos ht hi]
  refine ⟨v',⟨fun he => himp.ne (congrArg (fun v : supportVertices A b => g v) he),?_⟩,himp⟩
  have hsub : K ⊆ S ∩ S' := fun k hk => mem_inter.mpr ⟨erase_subset _ _ hk,hK hk⟩
  exact hcardK ▸ card_le_card hsub

end SphericalLogEnergy

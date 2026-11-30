/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PolyhedralVertexGraph
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Algebra.Module.Basic

noncomputable section
open Set Finset Module
open scoped Topology Classical
namespace SphericalLogEnergy

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]

/-- Arbitrarily small independent changes in the offsets make all simultaneous
support contacts independent, even if some physical site normals are dependent. -/
theorem dense_independent_contacts_global (A : ι → E →ₗ[ℝ] ℝ) :
    Dense {b : ι → ℝ | ∀ x : E, LinearIndependent ℝ (fun i : activePlanes A b x => A i)} := by
  classical
  let D := {S : Finset ι // ¬LinearIndependent ℝ (fun i : S => A i)}
  have hrel (S : D) := Fintype.not_linearIndependent_iff.mp S.property
  choose c hlin k hk using hrel
  let L (S : D) : (ι → ℝ) →L[ℝ] ℝ := ∑ j : (S:Finset ι), (c S j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j.val
  have hL (S : D) : L S ≠ 0 := by
    intro hz
    let e : ι → ℝ := Pi.single (k S).val 1
    have h := congrArg (fun T : (ι → ℝ) →L[ℝ] ℝ => T e) hz
    apply hk S
    have he (j : (S : Finset ι)) : e j.val=(if j=k S then 1 else 0) := by
      by_cases h : j=k S
      · simp [h,e]
      · have hn : j.val≠(k S).val := fun eq => h (Subtype.ext eq)
        simp [e,Pi.single_apply,h,hn,Ne.symm hn]
    change L S e=0 at h
    have sumEq : (∑ j : (S:Finset ι), (c S j)*e j.val)=c S (k S) := by
      rw [Finset.sum_eq_single (k S)]
      · rw [he,if_pos rfl,mul_one]
      · intro j _ hj
        rw [he,if_neg hj,mul_zero]
      · simp
    exact sumEq.symm.trans (show (∑ j : (S:Finset ι), (c S j)*e j.val)=0 from by
      change (∑ j : (S:Finset ι), ((c S j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j.val)) e=0 at h
      simpa only [_root_.sum_apply,_root_.smul_apply,smul_eq_mul,ContinuousLinearMap.proj_apply] using h)
  let U (S : D) := {b : ι → ℝ | L S b ≠ 0}
  have ho (S : D) : IsOpen (U S) := isOpen_ne_fun (L S).continuous continuous_const
  have hden (S : D) : Dense (U S) := by
    change Dense ((LinearMap.ker (L S).toLinearMap : Set (ι → ℝ))ᶜ)
    rw [←interior_eq_empty_iff_dense_compl]
    apply Set.not_nonempty_iff_eq_empty.mp
    intro hi
    have htop := (LinearMap.ker (L S).toLinearMap).eq_top_of_nonempty_interior' hi
    have hz := LinearMap.ker_eq_top.mp htop
    exact hL S (ContinuousLinearMap.ext (fun x => LinearMap.congr_fun hz x))
  have hD : Dense (⋂ i, U i) := by
    rw [←sInter_range]
    exact (Set.finite_range U).dense_sInter (Set.forall_mem_range.mpr ho) (Set.forall_mem_range.mpr hden)
  apply hD.mono
  intro b hb x
  by_contra hdep
  let S : D := ⟨activePlanes A b x,hdep⟩
  have hn := mem_iInter.mp hb S
  have e := congrArg (fun l : E →ₗ[ℝ] ℝ => l x) (hlin S)
  have hval (j : (S : Finset ι)) : A j x=b j := mem_activePlanes.mp j.property
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,hval,LinearMap.zero_apply] at e
  apply hn
  simpa [L,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply] using e

theorem dense_independent_contacts (A : ι → E →ₗ[ℝ] ℝ) : Dense {b : ι → ℝ | independentContacts A b} :=
  (dense_independent_contacts_global A).mono (show {b : ι → ℝ | ∀ x : E, LinearIndependent ℝ (fun i : activePlanes A b x => A i)} ⊆ _ from fun _ hb x _ => hb x)

end SphericalLogEnergy

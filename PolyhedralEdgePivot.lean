/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

noncomputable section
open Set Finset
namespace SphericalLogEnergy

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

def halfspaceBody (A : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ) : Set E := {x | ∀ i, A i x≤b i}

/-- From a feasible vertex, a direction strictly inside every active constraint
it leaves reaches the next support plane in a positive finite time. -/
theorem halfspace_ray_exit {A : ι → E →ₗ[ℝ] ℝ} {b : ι → ℝ}
    (hB : Bornology.IsBounded (halfspaceBody A b)) {x v : E} (hx : x ∈ halfspaceBody A b)
    (hv : v≠0) (hd : ∀ i, A i x=b i → A i v≤0) :
    ∃ t : ℝ, 0<t ∧ x+t • v ∈ halfspaceBody A b ∧
      (∃ j, 0<A j v ∧ A j (x+t • v)=b j) ∧
      ∀ j, A j x=b j → A j v=0 → A j (x+t • v)=b j := by
  classical
  let S := univ.filter (fun i => 0<A i v)
  have hS : S.Nonempty := by
    by_contra he
    have hnon : ∀ i, A i v≤0 := fun i => le_of_not_gt (fun h => he ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    obtain ⟨C,hC⟩ := hB.exists_norm_le
    let t := (|C|+‖x‖+1)/‖v‖
    have ht : 0≤t := by dsimp [t]; positivity
    have hmem : x+t • v ∈ halfspaceBody A b := by
      intro i
      rw [map_add,map_smul,smul_eq_mul]
      linarith [hx i,mul_nonpos_of_nonneg_of_nonpos ht (hnon i)]
    have hh := norm_sub_le (x+t • v) x
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht] at hh
    have hc : t*‖v‖=|C|+‖x‖+1 := div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)
    linarith [hC _ hmem,le_abs_self C]
  let ratio (i : ι) := (b i-A i x)/A i v
  obtain ⟨j,hj,hmin⟩ := S.exists_min_image ratio hS
  have hjp : 0<A j v := (mem_filter.mp hj).2
  have hstrict : A j x<b j := lt_of_le_of_ne (hx j) (fun e => hjp.not_ge (hd j e))
  have ht : 0<ratio j := div_pos (sub_pos.mpr hstrict) hjp
  have hjbound : ratio j*A j v=b j-A j x := div_mul_cancel₀ _ hjp.ne'
  refine ⟨ratio j,ht,?_,⟨j,hjp,?_⟩,?_⟩
  · intro i
    rw [map_add,map_smul,smul_eq_mul]
    by_cases h : 0<A i v
    · have hh := (le_div_iff₀ h).mp (hmin i (mem_filter.mpr ⟨mem_univ _,h⟩))
      linarith
    · linarith [hx i,mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt h)]
  · rw [map_add,map_smul,smul_eq_mul]
    linarith
  · intro i hix hiv
    rw [map_add,map_smul,hiv,smul_zero,add_zero,hix]

/-- A finite graph is connected on an upper level set if every member below
its unique maximum admits a strictly ascending edge inside the level set. -/
theorem improving_cut_connected {V : Type*} [Fintype V] (G : SimpleGraph V) (h : V → ℝ)
    {S : Set V} (hm : ∃ m ∈ S, ∀ x ∈ S, x≠m → ∃ y ∈ S, G.Adj x y ∧ h x<h y) :
    (G.induce S).Connected := by
  classical
  obtain ⟨m,hm,hstep⟩ := hm
  let H := G.induce S
  let v : S := ⟨m,hm⟩
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨v,?_⟩
  intro w
  by_contra hw
  let T := univ.filter (fun q : S => ¬ H.Reachable v q)
  have hwT : w ∈ T := mem_filter.mpr ⟨mem_univ _,hw⟩
  obtain ⟨q,hq,hmax⟩ := T.exists_max_image (fun q : S => h q) ⟨w,hwT⟩
  have hbad : ¬H.Reachable v q := (mem_filter.mp hq).2
  have hneq : (q:V)≠m := by
    intro he
    have hvq : v=q := Subtype.ext he.symm
    exact hbad (hvq ▸ SimpleGraph.Reachable.refl v)
  obtain ⟨y,hy,ha,hup⟩ := hstep _ q.property hneq
  let r : S := ⟨y,hy⟩
  have e : H.Adj q r := ha
  have hr : r ∈ T := mem_filter.mpr ⟨mem_univ _,fun hh => hbad (hh.trans e.symm.reachable)⟩
  exact hup.not_ge (hmax r hr)

end SphericalLogEnergy

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PolyhedralPairOffsets
import SphericalExposedStability

noncomputable section
open Set Finset Filter Real Metric Module
open scoped Classical Topology InnerProductSpace
namespace SphericalLogEnergy

def tetraCenter (Y : Fin 4 → Space) : Space := (1/4:ℝ) • ∑ i, Y i

def siteSupport (o y : Space) := (innerSL ℝ (y-o)).toLinearMap

theorem tetra_positive_direction {Y : Fin 4 → Space}
    (hY : ∀ v : Space, (∀ i : Fin 3, ⟪Y i.succ-Y 0,v⟫_ℝ=0) → v=0)
    {v : Space} (hv : v≠0) : ∃ i, 0<siteSupport (tetraCenter Y) (Y i) v := by
  classical
  by_contra! h
  have he : ∑ i, siteSupport (tetraCenter Y) (Y i) v=0 := by
    simp only [siteSupport,ContinuousLinearMap.coe_coe,innerSL_apply_apply,inner_sub_left,tetraCenter,real_inner_smul_left,sum_inner,Finset.sum_sub_distrib,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  have hall := (sum_eq_zero_iff_of_nonpos (fun i _ => h i)).mp he
  apply hv (hY v ?_)
  intro i
  have e := hall i.succ (mem_univ _)
  have e₀ := hall 0 (mem_univ _)
  change ⟪Y i.succ - tetraCenter Y,v⟫_ℝ=0 at e
  change ⟪Y 0 - tetraCenter Y,v⟫_ℝ=0 at e₀
  rw [inner_sub_left] at e e₀ ⊢
  linarith

/-- Four surrounding support normals bound every intersection of their
half-spaces, for arbitrary real offsets. -/
theorem support_body_bounded {A : Fin 4 → Space →ₗ[ℝ] ℝ} (hA : ∀ v : Space, v≠0 → ∃ i, 0<A i v)
    (b : Fin 4 → ℝ) : Bornology.IsBounded (halfspaceBody A b) := by
  let H (v : Space) := ∑ i, max (A i v) 0
  have hc : Continuous H := continuous_finsetSum _ fun i _ => (A i).continuous_of_finiteDimensional.max continuous_const
  obtain ⟨m,hm,hmin⟩ := (isCompact_sphere (0:Space) 1).exists_isMinOn (NormedSpace.sphere_nonempty.mpr zero_le_one) hc.continuousOn
  have hmn : m≠0 := ne_zero_of_mem_unit_sphere ⟨m,hm⟩
  obtain ⟨j,hj⟩ := hA m hmn
  have hpos : 0<H m := (lt_of_lt_of_le hj (le_max_left _ _)).trans_le (single_le_sum (f := fun i => max (A i m) 0) (fun _ _ => le_max_right ..) (mem_univ j))
  let M := ∑ i, max (b i) 0
  apply isBounded_iff_forall_norm_le.mpr ⟨M/H m,?_⟩
  intro x hx
  by_cases h0 : x=0
  · rw [h0,norm_zero]
    apply div_nonneg _ hpos.le
    exact sum_nonneg fun _ _ => le_max_right .. 
  have hn := norm_pos_iff.mpr h0
  let u := ‖x‖⁻¹ • x
  have hu : u ∈ sphere (0:Space) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤‖x‖⁻¹),inv_mul_cancel₀ hn.ne']
  have hmin' : H m≤H u := hmin hu
  have he : H u = ‖x‖⁻¹*H x := by
    unfold H u
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul,mul_max_of_nonneg _ _ (inv_nonneg.mpr hn.le),mul_zero]
  have hle : H x≤M := sum_le_sum fun i _ => max_le_max_right _ (hx i)
  rw [he,←div_eq_inv_mul,le_div_iff₀ hn] at hmin'
  exact (le_div_iff₀ hpos).mpr ((mul_comm _ _).trans_le (hmin'.trans hle))

theorem exposed_pair_normalized {ι : Type*} (X : ι → Space) (B : Fin 4 ↪ ι) {i j : ι}
    (hex : strictExposedPair X i j) :
    normalizedSupportPair (fun k => siteSupport (tetraCenter (X ∘ B)) (X k)) i j := by
  classical
  let o := tetraCenter (X ∘ B)
  obtain ⟨hij,hneq,n,he,hs⟩ := hex
  have hne : siteSupport o (X i)≠siteSupport o (X j) := by
    intro hh
    have h := LinearMap.congr_fun hh (X i-X j)
    change ⟪X i-o,X i-X j⟫_ℝ=⟪X j-o,X i-X j⟫_ℝ at h
    simp only [inner_sub_left] at h
    apply hneq
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [inner_sub_left]
    linarith
  have hle (k : ι) : ⟪n,X k⟫_ℝ≤⟪n,X i⟫_ℝ := by
    by_cases hki : k=i
    · simp [hki]
    by_cases hkj : k=j
    · simp [hkj,he]
    exact (hs k hki hkj).le
  have hother : ∃ t : Fin 4, B t≠i ∧ B t≠j := by
    by_contra! h
    have hp : (univ : Finset (Fin 4)).map B ⊆ {i,j} := by
      intro k hk
      obtain ⟨v,_,rfl⟩ := mem_map.mp hk
      by_cases hi : B v=i
      · simp [hi]
      · simp [h v hi]
    have hl := Finset.card_le_card hp
    rw [card_map,card_univ,Fintype.card_fin,card_pair hij] at hl
    omega
  obtain ⟨v,hvi,hvj⟩ := hother
  have hh : (∑ t : Fin 4, ⟪n,X (B t)⟫_ℝ)<∑ _ : Fin 4, ⟪n,X i⟫_ℝ :=
    sum_lt_sum (fun t _ => hle (B t)) ⟨v,mem_univ _,hs _ hvi hvj⟩
  have ho : ⟪n,o⟫_ℝ<⟪n,X i⟫_ℝ := by
    simp only [o,tetraCenter,real_inner_smul_right,inner_sum,Function.comp_apply]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    norm_num at hh
    linarith
  let c := ⟪n,X i⟫_ℝ-⟪n,o⟫_ℝ
  have hc : 0<c := sub_pos.mpr ho
  have hval (k : ι) : siteSupport o (X k) (c⁻¹ • n)=(⟪n,X k⟫_ℝ-⟪n,o⟫_ℝ)/c := by
    change ⟪X k-o,c⁻¹ • n⟫_ℝ=_
    rw [real_inner_smul_right,real_inner_comm,inner_sub_right,div_eq_inv_mul]
  refine ⟨hij,hne,c⁻¹ • n,?_,?_,?_⟩
  · rw [hval,div_self hc.ne']
  · rw [hval,←he,div_self hc.ne']
  · intro k hki hkj
    rw [hval,div_lt_one hc]
    exact sub_lt_sub_right (hs k hki hkj) _

end SphericalLogEnergy

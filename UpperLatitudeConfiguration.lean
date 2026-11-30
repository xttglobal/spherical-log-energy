/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import UpperLatitudeFiniteBlocks

noncomputable section
namespace SphericalLogEnergy.Latitude
open Finset Real

variable {V : Type*} [Fintype V] {r : ℕ}

private theorem sums_by_block (b : V → Fin r) (f : V × V → ℝ) :
    (∑ i : Fin r, ∑ t ∈ univ.filter (fun t : V × V => b t.1 = i ∧ b t.2 < i), f t) =
    ∑ t : V × V, if b t.2 < b t.1 then f t else 0 := by
  classical
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [sum_eq_single (b t.1)]
  · simp
  · intro i _ ne
    simp [Ne.symm ne]
  · simp

private theorem pair_partition (b : V → Fin r) (f : V × V → ℝ) (sym : ∀ u v, f (u,v)=f (v,u)) :
    ∑ t : V × V, f t =
      ∑ t ∈ univ.filter (fun t : V × V => b t.1 = b t.2), f t +
      2*(∑ i : Fin r, ∑ t ∈ univ.filter (fun t : V × V => b t.1 = i ∧ b t.2 < i), f t) := by
  classical
  let d (t : V × V) := if b t.1=b t.2 then f t else 0
  let l (t : V × V) := if b t.2<b t.1 then f t else 0
  have term (t : V × V) : f t = d t + l t + l t.swap := by
    rcases lt_trichotomy (b t.1) (b t.2) with h|h|h
    · simp [d,l,h,h.ne,h.asymm]
      obtain ⟨u,v⟩ := t
      exact sym u v
    · simp [d,l,h]
    · simp [d,l,h,h.ne.symm,h.asymm]
  have swapped : ∑ t : V × V, l t.swap = ∑ t : V × V, l t := (Equiv.prodComm V V).sum_comp l
  calc
    ∑ t : V × V, f t = ∑ t : V × V, (d t + l t + l t.swap) := sum_congr rfl (fun t _ => term t)
    _ = _ := by rw [sum_add_distrib,sum_add_distrib,swapped,sums_by_block,sum_filter]; ring

/-- A finite injectively indexed family gives a physical ordered-energy competitor. -/
theorem upper_by_indexed_points (X : V → Point) (inj : Function.Injective X) :
    minimumEnergy (Fintype.card V) ≤ ∑ t : V × V, -log (dist (X t.1) (X t.2)) := by
  classical
  let e := Fintype.equivFin V
  let Y := X ∘ e.symm
  obtain ⟨Z,hZ⟩ := exists_minimizer (Fintype.card V)
  rw [hZ.minimumEnergy_eq]
  apply (hZ.2 Y (inj.comp e.symm.injective)).trans_eq
  have all (i : Fin (Fintype.card V)) : ∑ j ∈ univ.erase i, -log (dist (Y i) (Y j)) =
      ∑ j, -log (dist (Y i) (Y j)) := by
    rw [←sum_erase_add _ _ (mem_univ i)]
    simp
  rw [orderedEnergy]
  simp_rw [all]
  rw [Fintype.sum_prod_type]
  apply (e.symm.sum_comp (fun v : V => ∑ j, -log (dist (X v) (Y j)))).trans
  exact sum_congr rfl (fun v _ => e.symm.sum_comp (fun w : V => -log (dist (X v) (X w))))

/-- A physical configuration with prescribed blocks. The upper bound keeps
all interactions internal to a block and uses the exact circular mean across
different blocks, counting every pair in both orders. The block labels
increase from the outer stereographic circles towards the inner ones. -/
theorem upper_by_latitude_blocks (p : Point) (b : V → Fin r) (z : V → ℂ) (nz : ∀ v, z v ≠ 0)
    (within : ∀ u v, b u = b v → z u = z v → u = v)
    (distinct : ∀ u v, b u ≠ b v → ‖z u‖ ≠ ‖z v‖) :
    minimumEnergy (Fintype.card V) ≤
      ∑ t ∈ univ.filter (fun t : V × V => b t.1=b t.2),
        -log (dist (chartPoint p (z t.1)) (chartPoint p (z t.2))) +
      2*(∑ i : Fin r, ∑ t ∈ univ.filter (fun t : V × V => b t.1 = i ∧ b t.2 < i), outerEnergy (z t.1) (z t.2)) := by
  classical
  obtain ⟨g,unit,bound⟩ := exists_good_block_rotations p b z nz
  let X (v : V) := chartPoint p (g (b v)*z v)
  have inj : Function.Injective X := by
    intro u v eq
    have e := chartPoint_injective p eq
    by_cases same : b u = b v
    · apply within u v same
      rw [same] at e
      exact mul_left_cancel₀ (fun h => by simpa only [h,norm_zero,zero_ne_one] using unit (b v)) e
    · have h := congrArg norm e
      simp only [norm_mul,unit,one_mul] at h
      exact (distinct u v same h).elim
  let F (t : V × V) := -log (dist (X t.1) (X t.2))
  apply (upper_by_indexed_points X inj).trans
  rw [pair_partition b F (fun u v => by simp [F,dist_comm])]
  apply add_le_add
  · apply sum_le_sum
    intro t ht
    have eq := (mem_filter.mp ht).2
    change -log (dist (chartPoint p _) (chartPoint p _)) ≤ _
    rw [eq,rotate_chord p (unit (b t.2))]
  · exact mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => bound i)) (by norm_num)

/-- Pairwise form of the block bound, ready for grouping by individual rows. -/
def blockCost (p : Point) (i j : Fin r) (u v : ℂ) : ℝ :=
  if i=j then -log (dist (chartPoint p u) (chartPoint p v))
  else if i<j then outerEnergy v u else outerEnergy u v

theorem blockCost_swap (p : Point) (i j : Fin r) (u v : ℂ) :
    blockCost p i j u v = blockCost p j i v u := by
  rcases lt_trichotomy i j with h|h|h
  · simp [blockCost,h,h.asymm,h.ne,h.ne.symm]
  · subst j; simp [blockCost,dist_comm]
  · simp [blockCost,h,h.asymm,h.ne,h.ne.symm]

theorem upper_by_block_cost (p : Point) (b : V → Fin r) (z : V → ℂ) (nz : ∀ v, z v ≠ 0)
    (within : ∀ u v, b u = b v → z u = z v → u = v)
    (distinct : ∀ u v, b u ≠ b v → ‖z u‖ ≠ ‖z v‖) :
    minimumEnergy (Fintype.card V) ≤ ∑ u : V, ∑ v : V, blockCost p (b u) (b v) (z u) (z v) := by
  classical
  let f := fun t : V × V => blockCost p (b t.1) (b t.2) (z t.1) (z t.2)
  have h := pair_partition b f (fun u v => blockCost_swap ..)
  apply (upper_by_latitude_blocks p b z nz within distinct).trans_eq
  change _ = ∑ u : V, ∑ v : V, f (u,v)
  rw [← Fintype.sum_prod_type,h]
  congr 1
  · refine sum_congr rfl fun t ht => ?_
    simp only [f,blockCost,(mem_filter.mp ht).2,if_true]
  · congr 1
    refine sum_congr rfl fun i _ => sum_congr rfl fun t ht => ?_
    obtain ⟨hi,hj⟩ := (mem_filter.mp ht).2
    simp [f,blockCost,hi,hj.ne.symm,hj.asymm]

end SphericalLogEnergy.Latitude

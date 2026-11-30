/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LatitudeBlockRotation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

noncomputable section
namespace SphericalLogEnergy.Latitude
open Finset Real

variable {V : Type*} [Fintype V] {r : ℕ}

private def earlierPairs (block : V → Fin r) (i : Fin r) : Finset (V × V) :=
  univ.filter fun t => block t.1 = i ∧ block t.2 < i

/-- The energy of a cross pair after averaging the inner block rotation; the
outer coordinate is the second argument. -/
def outerEnergy (z w : ℂ) : ℝ := -log (2/(chartScale z*chartScale w)*‖w‖)

private def rotated (p : Point) (block : V → Fin r) (z : V → ℂ) (g : Fin r → ℂ) (v : V) :=
  chartPoint p (g (block v)*z v)

private theorem scale_phase {u : ℂ} (h : ‖u‖=1) (w : ℂ) : chartScale (u*w) = chartScale w := by
  simp [chartScale,norm_mul,h]

private theorem one_block (p : Point) (block : V → Fin r) (z : V → ℂ) (nonzero : ∀ v, z v ≠ 0)
    (i : Fin r) (g : Fin r → ℂ) (unit : ∀ j, ‖g j‖=1) :
    ∃ u : ℂ, ‖u‖=1 ∧
      ∑ t ∈ earlierPairs block i, -log (dist (rotated p block z (Function.update g i u) t.1)
        (rotated p block z (Function.update g i u) t.2)) ≤
      ∑ t ∈ earlierPairs block i, outerEnergy (z t.1) (z t.2) := by
  classical
  let S := earlierPairs block i
  let A (t : V × V) := 2/(chartScale (z t.1)*chartScale (z t.2))*‖z t.2‖
  obtain ⟨u,hu,H⟩ := rotate_block_product S p (fun t => z t.1) (fun t => g (block t.2)*z t.2)
  simp only [scale_phase (unit _),norm_mul,unit,one_mul] at H
  let B (t : V × V) := dist (chartPoint p (u*z t.1)) (chartPoint p (g (block t.2)*z t.2))
  change (∏ t ∈ S, A t) ≤ ∏ t ∈ S, B t at H
  have ap (t : V × V) : 0 < A t := mul_pos (div_pos (by norm_num) (mul_pos (chartScale_pos _) (chartScale_pos _))) (norm_pos_iff.mpr (nonzero _))
  have pa := prod_pos (s:=S) (fun t _ => ap t)
  have bb : ∀ t ∈ S, B t ≠ 0 := prod_ne_zero_iff.mp (pa.trans_le H).ne'
  have logs := log_le_log pa H
  rw [log_prod (fun t _ => (ap t).ne'),log_prod bb] at logs
  refine ⟨u,hu,?_⟩
  rw [sum_neg_distrib]
  change _ ≤ ∑ t ∈ S, -log (A t)
  rw [sum_neg_distrib,neg_le_neg_iff]
  refine logs.trans_eq (sum_congr rfl fun t ht => ?_)
  obtain ⟨inI,earlier⟩ := (mem_filter.mp ht).2
  simp only [rotated,inI,Function.update_self,Function.update_of_ne earlier.ne,B]

/-- Rotate every inner block after the outer ones have been placed. Each new
block simultaneously attains the comparison for all its cross pairs with the
previous blocks. -/
theorem exists_good_block_rotations (p : Point) (block : V → Fin r) (z : V → ℂ) (nz : ∀ v, z v ≠ 0) :
    ∃ g : Fin r → ℂ, (∀ i, ‖g i‖=1) ∧ ∀ i,
      ∑ t ∈ univ.filter (fun t : V × V => block t.1 = i ∧ block t.2 < i),
        -log (dist (chartPoint p (g (block t.1)*z t.1)) (chartPoint p (g (block t.2)*z t.2))) ≤
      ∑ t ∈ univ.filter (fun t : V × V => block t.1 = i ∧ block t.2 < i), outerEnergy (z t.1) (z t.2) := by
  classical
  let good (i : Fin r) (g : Fin r → ℂ) := ∑ t ∈ earlierPairs block i,
    -log (dist (rotated p block z g t.1) (rotated p block z g t.2)) ≤
      ∑ t ∈ earlierPairs block i, outerEnergy (z t.1) (z t.2)
  have build (n : ℕ) : ∃ g : Fin r → ℂ, (∀ j, ‖g j‖=1) ∧ ∀ i, i.val<n → good i g := by
    induction n with
    | zero => exact ⟨fun _ => 1,fun _ => norm_one,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ n ih =>
      obtain ⟨g,unit,done⟩ := ih
      by_cases hn : n < r
      · let i : Fin r := ⟨n,hn⟩
        obtain ⟨u,hu,step⟩ := one_block p block z nz i g unit
        refine ⟨Function.update g i u,fun j => ?_,fun j hj => ?_⟩
        · by_cases eq : j=i
          · subst j; rw [Function.update_self]; exact hu
          · rw [Function.update_of_ne eq]; exact unit j
        · by_cases eq : j=i
          · subst j; exact step
          · have prev : j.val<n := by have ne : j.val ≠ n := fun h => eq (Fin.ext h); omega
            apply le_trans _ (done j prev)
            apply sum_le_sum
            intro t ht
            obtain ⟨first,second⟩ := (mem_filter.mp ht).2
            have ne₁ : block t.1 ≠ i := fun h => eq (first.symm.trans h)
            have ne₂ : block t.2 ≠ i := by
              have ji : j < i := prev
              exact (lt_trans second ji).ne
            simp only [rotated,Function.update_of_ne ne₁,Function.update_of_ne ne₂,le_refl]
      · exact ⟨g,unit,fun j _ => done j (lt_of_lt_of_le j.isLt (by omega))⟩
  obtain ⟨g,unit,h⟩ := build r
  exact ⟨g,unit,fun i => h i i.isLt⟩

end SphericalLogEnergy.Latitude

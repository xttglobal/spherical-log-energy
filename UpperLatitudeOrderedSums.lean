/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import UpperLatitudeHeightPartition
import Mathlib.Data.Sigma.Order
import Mathlib.Data.Sum.Order
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

noncomputable section
namespace SphericalLogEnergy.Latitude
open Finset

/-- Big operators over order-type synonyms, retaining their displayed constructors. -/
theorem latitude_sum_split {α β A : Type*} [Fintype α] [Fintype β] [AddCommMonoid A]
    (f : (α ⊕ₗ β) → A) :
    ∑ j, f j = (∑ i : α, f (toLex (Sum.inl i))) + ∑ i : β, f (toLex (Sum.inr i)) :=
  Fintype.sum_sum_type (fun j : α ⊕ β => f (toLex j))

theorem latitude_sum_fibres {α A : Type*} {β : α → Type*} [Fintype α] [∀ i, Fintype (β i)] [AddCommMonoid A]
    (f : (Σₗ i, β i) → A) :
    ∑ j, f j = ∑ i, ∑ k, f (toLex ⟨i,k⟩) :=
  Fintype.sum_sigma (fun j : Sigma β => f (toLex j))

theorem latitude_prefix_inl {α β : Type*} [Fintype α] [Fintype β] [LinearOrder α] [LinearOrder β]
    (f : (α ⊕ₗ β) → ℕ) (i : α) :
    rowPrefix f (toLex (Sum.inl i)) = rowPrefix (fun j : α => f (toLex (Sum.inl j))) i := by
  classical
  simp only [rowPrefix,sum_filter,latitude_sum_split,Sum.Lex.inl_lt_inl_iff,Sum.Lex.not_inr_lt_inl,if_false,
    sum_const_zero,add_zero]

theorem latitude_prefix_inr {α β : Type*} [Fintype α] [Fintype β] [LinearOrder α] [LinearOrder β]
    (f : (α ⊕ₗ β) → ℕ) (i : β) :
    rowPrefix f (toLex (Sum.inr i)) = (∑ j : α, f (toLex (Sum.inl j))) +
      rowPrefix (fun j : β => f (toLex (Sum.inr j))) i := by
  classical
  simp only [rowPrefix,sum_filter,latitude_sum_split,Sum.Lex.inr_lt_inr_iff,Sum.Lex.inl_lt_inr,if_true]

theorem latitude_fibre_lt {α : Type*} {β : α → Type*} [LinearOrder α] [∀ i, LinearOrder (β i)] {a : α} (k l : β a) :
    (toLex (⟨a,k⟩ : Sigma β)) < toLex ⟨a,l⟩ ↔ k < l := by
  constructor
  · intro h
    rcases Sigma.Lex.lt_def.mp h with ha | ⟨e,he⟩
    · exact (lt_irrefl a ha).elim
    · have er : e = rfl := Subsingleton.elim _ _
      rw [er] at he
      exact he
  · intro h
    exact Sigma.Lex.right k l h

theorem latitude_fibre_prefix {α : Type*} {β : α → Type*} [Fintype α] [∀ i,Fintype (β i)]
    [LinearOrder α] [∀ i,LinearOrder (β i)] (f : (Σₗ i, β i) → ℕ) (a : α) (k : β a) :
    rowPrefix f (toLex ⟨a,k⟩) = rowPrefix (fun b : α => ∑ j, f (toLex ⟨b,j⟩)) a +
      rowPrefix (fun j : β a => f (toLex ⟨a,j⟩)) k := by
  classical
  simp only [rowPrefix,sum_filter,latitude_sum_fibres]
  have single : (∑ i : α, if a=i then ∑ j : β a, (if j<k then f (toLex ⟨a,j⟩) else 0) else 0) =
      ∑ j : β a, (if j<k then f (toLex ⟨a,j⟩) else 0) := by simp
  rw [← single,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases lt_trichotomy i a with hi|hi|hi
  · have all (j : β i) : (toLex (⟨i,j⟩ : Sigma β)) < toLex ⟨a,k⟩ := Sigma.Lex.lt_def.mpr (.inl hi)
    simp only [all,if_true,hi,hi.ne.symm,if_false,add_zero]
  · subst i
    have same (j : β a) : ((toLex (⟨a,j⟩ : Sigma β)) < toLex ⟨a,k⟩) ↔ j<k := latitude_fibre_lt ..
    simp only [same,lt_irrefl,if_false,if_true,zero_add]
  · have none (j : β i) : ¬ (toLex (⟨i,j⟩ : Sigma β)) < toLex ⟨a,k⟩ := fun h => (not_lt_of_gt (Sigma.Lex.lt_def.mpr (.inl hi))) h
    simp only [none,hi.asymm,hi.ne,if_false,sum_const_zero,add_zero]

theorem odd_row_sum (q : ℕ) : ∑ i : Fin q, (2*i.val+1) = q^2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => 2*i+1)]
  induction q with
  | zero => simp
  | succ q h => rw [sum_range_succ,h]; ring

theorem odd_prefix {q : ℕ} (i : Fin q) : rowPrefix (fun j : Fin q => 2*j.val+1) i = i.val^2 := by
  classical
  rw [rowPrefix,sum_filter]
  change (∑ j : Fin q, if j.val < i.val then 2*j.val+1 else 0) = _
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < i.val then 2*j+1 else 0)]
  rw [←sum_filter,show (range q).filter (fun j => j < i.val) = range i.val by
    ext j; simp only [mem_filter,mem_range]; omega]
  exact (Fin.sum_univ_eq_sum_range (fun j => 2*j+1) i.val).symm.trans (odd_row_sum i.val)

theorem constant_prefix {q : ℕ} (i : Fin q) (n : ℕ) : rowPrefix (fun _ : Fin q => n) i = i.val*n := by
  classical
  rw [rowPrefix,show univ.filter (· < i) = Iio i by ext; simp]
  simp

end SphericalLogEnergy.Latitude

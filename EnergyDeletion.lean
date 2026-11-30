/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphericalEnergy
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
namespace SphericalLogEnergy
open Finset Real Filter
open scoped Topology

private theorem fullEnergy {n : ℕ} (X : Configuration n) :
    orderedEnergy X = ∑ i,∑ j, -log (dist (X i) (X j)) := by
  apply sum_congr rfl
  intro i _
  rw [← add_sum_erase _ (fun j => -log (dist (X i) (X j))) (mem_univ i)]
  simp

private theorem deletion_identity {n : ℕ} (X : Configuration (n+1)) (i : Fin (n+1)) :
    orderedEnergy (X ∘ i.succAbove) + 2*(∑ j,-log (dist (X i) (X j))) = orderedEnergy X := by
  let f (j k : Fin (n+1)) := -log (dist (X j) (X k))
  have hj (j : Fin (n+1)) : ∑ k,f j k = f j i + ∑ k : Fin n,f j (i.succAbove k) :=
    Fin.sum_univ_succAbove _ i
  have hs : (∑ j : Fin n,f (i.succAbove j) i) = ∑ j,f i j := by
    rw [hj i,show f i i = 0 by simp [f],zero_add]
    exact sum_congr rfl (fun j _ => by simp [f,dist_comm])
  have ht := Fin.sum_univ_succAbove (fun j => ∑ k,f j k) i
  simp_rw [show (fun j : Fin n => ∑ k,f (i.succAbove j) k) =
    (fun j : Fin n => f (i.succAbove j) i + ∑ k : Fin n,f (i.succAbove j) (i.succAbove k)) from
    funext (fun j => hj _)] at ht
  rw [sum_add_distrib,hs] at ht
  rw [fullEnergy,fullEnergy]
  change (∑ j : Fin n,∑ k : Fin n,f (i.succAbove j) (i.succAbove k))+2*(∑ j,f i j) = ∑ j,∑ k,f j k
  linarith

theorem minimum_deletion (n : ℕ) :
    ((n:ℝ)+1)*minimumEnergy n ≤ ((n:ℝ)-1)*minimumEnergy (n+1) := by
  obtain ⟨X,hX⟩ := exists_minimizer (n+1)
  obtain ⟨Y,hY⟩ := exists_minimizer n
  have h (i : Fin (n+1)) : minimumEnergy n + 2*(∑ j,-log (dist (X i) (X j))) ≤ orderedEnergy X := by
    rw [hY.minimumEnergy_eq,← deletion_identity X i]
    exact add_le_add (hY.2 _ (hX.1.comp Fin.succAbove_right_injective)) le_rfl
  have H := sum_le_sum (s:=univ) (fun i _ => h i)
  rw [sum_add_distrib,← mul_sum,← fullEnergy] at H
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at H
  rw [hX.minimumEnergy_eq]
  linarith

def minimumPerPair (n : ℕ) := minimumEnergy n/((n:ℝ)*((n:ℝ)-1))

theorem minimumPerPair_mono : MonotoneOn minimumPerPair (Set.Ici 2) := by
  apply monotoneOn_nat_Ici_of_le_succ
  intro n hn
  have hp : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn₁ : 0 < (n:ℝ)-1 := by linarith
  have hn₀ : 0 < (n:ℝ) := by linarith
  simp only [minimumPerPair,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h := mul_le_mul_of_nonneg_left (minimum_deletion n) (by positivity : 0 ≤ (n:ℝ))
  linarith

theorem upper_from_larger_configuration {n m : ℕ} (hn : 2 ≤ n) (hnm : n ≤ m) :
    normalizedCoefficient n ≤ normalizedCoefficient m +
      (((m:ℝ)-n)/((m:ℝ)-1))*(log m/2-normalizedCoefficient m-background) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hnm' : (n:ℝ) ≤ m := by exact_mod_cast hnm
  have hn₀ : 0 < (n:ℝ) := by linarith
  have hn₁ : 0 < (n:ℝ)-1 := by linarith
  have hm₀ : 0 < (m:ℝ) := by linarith
  have hm₁ : 0 < (m:ℝ)-1 := by linarith
  have h := minimumPerPair_mono hn (hn.trans hnm) hnm
  change minimumEnergy n/_ ≤ minimumEnergy m/_ at h
  have hp := (div_le_div_iff₀ (by positivity) (by positivity)).mp h
  have hl := log_le_log (by linarith : 0 < (n:ℝ)) hnm'
  unfold normalizedCoefficient
  field_simp [show (n:ℝ) ≠ 0 by linarith,show (m:ℝ) ≠ 0 by linarith,
    show (m:ℝ)-1 ≠ 0 by linarith]
  nlinarith [mul_nonneg (show 0 ≤ (m:ℝ)*n*((m:ℝ)-1) by positivity) (sub_nonneg.mpr hl)]

end SphericalLogEnergy

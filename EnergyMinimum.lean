/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphereChart
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section

namespace SphericalLogEnergy

open Finset Metric

abbrev Configuration (N : ℕ) := Fin N → Point

def orderedEnergy {N : ℕ} (X : Configuration N) : ℝ :=
  ∑ i, ∑ j ∈ univ.erase i, -Real.log (dist (X i) (X j))

def minimumEnergy (N : ℕ) : ℝ :=
  sInf {e | ∃ X : Configuration N, Function.Injective X ∧ orderedEnergy X = e}

def IsMinimizer {N : ℕ} (X : Configuration N) : Prop :=
  Function.Injective X ∧ ∀ Y : Configuration N, Function.Injective Y → orderedEnergy X ≤ orderedEnergy Y

def Separated {N : ℕ} (X : Configuration N) (δ : ℝ) : Prop :=
  ∀ i j, i ≠ j → δ ≤ dist (X i) (X j)

def rowProduct {N : ℕ} (X : Configuration N) (i : Fin N) (y : Point) : ℝ :=
  ∏ j ∈ univ.erase i, dist y (X j)

def distanceProduct {N : ℕ} (X : Configuration N) : ℝ :=
  ∏ i, rowProduct X i (X i)

theorem distanceProduct_nonneg {N : ℕ} (X : Configuration N) : 0 ≤ distanceProduct X :=
  prod_nonneg fun _ _ => prod_nonneg fun _ _ => dist_nonneg

theorem distanceProduct_pos_iff {N : ℕ} (X : Configuration N) :
    0 < distanceProduct X ↔ Function.Injective X := by
  constructor
  · intro hp i j he
    by_contra hij
    have hj : j ∈ univ.erase i := mem_erase.mpr ⟨Ne.symm hij, mem_univ _⟩
    have hr : rowProduct X i (X i) = 0 :=
      prod_eq_zero hj (dist_eq_zero.mpr he)
    exact hp.ne' (prod_eq_zero (mem_univ i) hr)
  · intro hi
    exact prod_pos fun _ _ => prod_pos fun _ hj => dist_pos.mpr (hi.ne (ne_of_mem_erase hj).symm)

theorem energy_eq_neg_log_product {N : ℕ} {X : Configuration N} (h : Function.Injective X) :
    orderedEnergy X = -Real.log (distanceProduct X) := by
  have hp (i : Fin N) : ∀ j ∈ univ.erase i, dist (X i) (X j) ≠ 0 :=
    fun j hj => dist_ne_zero.mpr (h.ne (ne_of_mem_erase hj).symm)
  simp only [orderedEnergy, distanceProduct, rowProduct, Real.log_prod
    (fun i (_ : i ∈ univ) => prod_ne_zero_iff.mpr (hp i)),
    Real.log_prod (hp _), sum_neg_distrib]

theorem maximizer_iff_minimizer {N : ℕ} {X : Configuration N} (hi : Function.Injective X) :
    (∀ Y : Configuration N, distanceProduct Y ≤ distanceProduct X) ↔ IsMinimizer X := by
  constructor
  · intro h
    refine ⟨hi, fun Y hy => ?_⟩
    rw [energy_eq_neg_log_product hi, energy_eq_neg_log_product hy, neg_le_neg_iff]
    exact Real.log_le_log ((distanceProduct_pos_iff Y).2 hy) (h Y)
  · intro hm Y
    by_cases hy : Function.Injective Y
    · have he := hm.2 Y hy
      rw [energy_eq_neg_log_product hi, energy_eq_neg_log_product hy, neg_le_neg_iff] at he
      exact (Real.log_le_log_iff ((distanceProduct_pos_iff Y).2 hy)
        ((distanceProduct_pos_iff X).2 hi)).1 he
    · exact (not_lt.mp (mt (distanceProduct_pos_iff Y).1 hy)).trans (distanceProduct_nonneg X)

theorem exists_minimizer (N : ℕ) : ∃ X : Configuration N, IsMinimizer X := by
  let p : Point := ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by simp⟩
  let Y : Configuration N := fun i => chartPoint p (i.val : ℂ)
  have hy : Function.Injective Y := fun i j h =>
    Fin.ext (Nat.cast_inj.mp (chartPoint_injective p h))
  have hc : Continuous (@distanceProduct N) := by
    unfold distanceProduct rowProduct
    fun_prop
  obtain ⟨X, _, hmax⟩ := isCompact_univ.exists_isMaxOn
    ⟨Y, Set.mem_univ Y⟩ hc.continuousOn
  have hX (Z : Configuration N) := hmax (Set.mem_univ Z)
  have hi := (distanceProduct_pos_iff X).1 (((distanceProduct_pos_iff Y).2 hy).trans_le (hX Y))
  exact ⟨X, (maximizer_iff_minimizer hi).1 hX⟩

theorem IsMinimizer.minimumEnergy_eq {N : ℕ} {X : Configuration N} (hm : IsMinimizer X) :
    minimumEnergy N = orderedEnergy X := by
  apply IsLeast.csInf_eq
  exact ⟨⟨X, hm.1, rfl⟩, fun _ ⟨Y, hy, he⟩ => he ▸ hm.2 Y hy⟩

private def fixedProduct {N : ℕ} (X : Configuration N) (i : Fin N) : ℝ :=
  ∏ j ∈ univ.erase i, ∏ k ∈ (univ.erase j).erase i, dist (X j) (X k)

private theorem product_factor {N : ℕ} (X : Configuration N) (i : Fin N) :
    distanceProduct X = rowProduct X i (X i) ^ 2 * fixedProduct X i := by
  rw [distanceProduct, ← mul_prod_erase _ _ (mem_univ i)]
  have hj (j : Fin N) (h : j ∈ univ.erase i) : rowProduct X j (X j) =
      dist (X i) (X j) * ∏ k ∈ (univ.erase j).erase i, dist (X j) (X k) := by
    rw [dist_comm (X i), rowProduct, mul_prod_erase _ (fun k => dist (X j) (X k)) (mem_erase.mpr
      ⟨(ne_of_mem_erase h).symm, mem_univ _⟩)]
  rw [prod_congr rfl hj, prod_mul_distrib, fixedProduct, pow_two, mul_assoc]
  rfl

theorem IsMinimizer.rowProduct_max {N : ℕ} {X : Configuration N} (hm : IsMinimizer X)
    (i : Fin N) (y : Point) : rowProduct X i y ≤ rowProduct X i (X i) := by
  classical
  let Y := Function.update X i y
  have h := (maximizer_iff_minimizer hm.1).2 hm Y
  rw [product_factor Y i, product_factor X i] at h
  have hf : fixedProduct Y i = fixedProduct X i := by
    apply prod_congr rfl
    intro j hj
    apply prod_congr rfl
    intro k hk
    simp [Y, Function.update_of_ne (ne_of_mem_erase hj), Function.update_of_ne (ne_of_mem_erase hk)]
  have hr : rowProduct Y i (Y i) = rowProduct X i y := by
    apply prod_congr rfl
    intro j hj
    simp [Y, Function.update_of_ne (ne_of_mem_erase hj)]
  rw [hf, hr] at h
  have hpos : 0 < fixedProduct X i := prod_pos fun j _ => prod_pos fun k hk =>
    dist_pos.mpr (hm.1.ne (ne_of_mem_erase (mem_of_mem_erase hk)).symm)
  have hs := (mul_le_mul_iff_left₀ hpos).mp h
  have hnon : 0 ≤ rowProduct X i (X i) := prod_nonneg fun _ _ => dist_nonneg
  nlinarith

end SphericalLogEnergy

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import UpperLatitudeMidpoint

noncomputable section
namespace SphericalLogEnergy.Latitude
open Finset Real Set MeasureTheory

variable {ι : Type*} [LinearOrder ι]

/-- Integrals over consecutive strips telescope for arbitrary finite ordered
sets and unequal weights. -/
theorem sum_prefix_integrals (s : Finset ι) (w : ι → ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
    (∑ i ∈ s, let a := ∑ j ∈ s.filter (· < i), w j
      ∫ t in a..a+w i, f t) = ∫ t in (0:ℝ)..∑ i ∈ s, w i, f t := by
  classical
  induction s using induction_on_max with
  | empty => simp
  | insert k s top ih =>
    have nk : k ∉ s := fun h => (lt_irrefl _ (top k h))
    have last : (insert k s).filter (· < k) = s := by
      rw [filter_insert]; simp [filter_true_of_mem top]
    have prev (i : ι) (hi : i ∈ s) : (insert k s).filter (· < i) = s.filter (· < i) := by
      rw [filter_insert]; simp [(top i hi).asymm]
    rw [sum_insert nk, sum_insert nk, last]
    simp_rw [add_comm (w k)]
    rw [add_comm (∫ t in (∑ j ∈ s, w j).._, f t)]
    apply Eq.trans _ (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 (∑ j ∈ s, w j)) (hf.intervalIntegrable _ _))
    rw [← ih]
    exact congrArg (· + _) (sum_congr rfl (fun i hi => by rw [prev i hi]))

variable [Fintype ι]

def rowPrefix (n : ι → ℕ) (i : ι) := ∑ j ∈ univ.filter (· < i), n j

def rowMass (n : ι → ℕ) (N : ℝ) (i : ι) := (n i:ℝ)/N

def rowLeft (n : ι → ℕ) (N : ℝ) (i : ι) := (rowPrefix n i:ℝ)/N

def rowHeight (n : ι → ℕ) (N : ℝ) (i : ι) := rowLeft n N i + rowMass n N i/2

theorem mul_rowHeight (n : ι → ℕ) {N : ℝ} (hN : 0<N) (i : ι) :
    N*rowHeight n N i = (rowPrefix n i:ℝ) + (n i:ℝ)/2 := by
  dsimp only [rowHeight,rowMass,rowLeft]; field_simp [hN.ne']

theorem rowLeft_eq_sum (n : ι → ℕ) (N : ℝ) (i : ι) :
    rowLeft n N i = ∑ j ∈ univ.filter (· < i), rowMass n N j := by
  simp only [rowLeft, rowPrefix, rowMass, Nat.cast_sum, sum_div]

omit [LinearOrder ι] in
theorem sum_rowMass (n : ι → ℕ) {N : ℝ} (hN : 0<N) (total : (∑ i, (n i : ℝ))=N) :
    ∑ i, rowMass n N i = 1 := by
  simp only [rowMass, ←sum_div, total, div_self hN.ne']

theorem prefix_add_count_add_suffix (n : ι → ℕ) (i : ι) :
    rowPrefix n i + n i + (∑ j ∈ univ.filter (i < ·), n j) = ∑ j, n j := by
  classical
  have single : (∑ j, if j=i then n j else 0) = n i := by simp
  rw [rowPrefix, ←single, sum_filter, sum_filter, ←sum_add_distrib, ←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy j i with h|h|h
  · simp [h,h.ne,h.asymm]
  · simp [h]
  · simp [h,h.ne.symm,h.asymm]

theorem row_bounds (n : ι → ℕ) {N : ℝ} (hN : 0<N) (total : (∑ i, (n i : ℝ)) = N)
    (hn : ∀ i, 0 < n i) (i : ι) :
    0 ≤ rowLeft n N i ∧ 0 < rowMass n N i ∧ rowLeft n N i + rowMass n N i ≤ 1 := by
  have natBound := prefix_add_count_add_suffix n i
  have b : rowPrefix n i + n i ≤ ∑ j, n j := by omega
  have b' : (rowPrefix n i:ℝ) + (n i:ℝ) ≤ ∑ j, (n j:ℝ) := by exact_mod_cast b
  refine ⟨div_nonneg (Nat.cast_nonneg _) hN.le, div_pos (Nat.cast_pos.mpr (hn i)) hN, ?_⟩
  rw [rowLeft, rowMass, ←add_div, div_le_one hN, ←total]
  exact b'

theorem rowHeight_mem (n : ι → ℕ) {N : ℝ} (hN : 0<N) (total : (∑ i, (n i : ℝ)) = N)
    (hn : ∀ i, 0 < n i) (i : ι) : rowHeight n N i ∈ Set.Ioo 0 1 := by
  obtain ⟨ha, hw, hb⟩ := row_bounds n hN total hn i
  dsimp only [rowHeight]; constructor <;> linarith

theorem rowHeight_strictMono (n : ι → ℕ) {N : ℝ} (hN : 0<N) (hn : ∀ i, 0<n i) :
    StrictMono (rowHeight n N) := by
  classical
  intro i j hij
  have inc : insert i (univ.filter (· < i)) ⊆ univ.filter (· < j) := by
    intro k hk
    rcases mem_insert.mp hk with rfl | hl
    · exact mem_filter.mpr ⟨mem_univ _, hij⟩
    · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hl).2.trans hij⟩
  have sums := sum_le_sum_of_subset_of_nonneg inc (fun k _ _ => Nat.zero_le (n k))
  rw [sum_insert (by simp)] at sums
  have h : (n i:ℝ) + (rowPrefix n i:ℝ) ≤ (rowPrefix n j:ℝ) := by exact_mod_cast sums
  have sep : rowLeft n N i + rowMass n N i ≤ rowLeft n N j := by
    rw [rowLeft,rowLeft,rowMass, ←add_div]
    exact div_le_div_of_nonneg_right (by linarith) hN.le
  have pos (k : ι) : 0 < rowMass n N k := div_pos (Nat.cast_pos.mpr (hn k)) hN
  dsimp only [rowHeight]
  linarith [pos i, pos j]

theorem sum_stripEntropy_integrals (n : ι → ℕ) {N : ℝ} (hN : 0<N) (total : (∑ i, (n i : ℝ)) = N) :
    (∑ i, ∫ t in rowLeft n N i..rowLeft n N i + rowMass n N i, stripEntropy t) = -(1/2:ℝ) := by
  simp_rw [rowLeft_eq_sum]
  rw [sum_prefix_integrals _ _ _ continuous_stripEntropy, sum_rowMass n hN total, stripEntropy_integral]

end SphericalLogEnergy.Latitude

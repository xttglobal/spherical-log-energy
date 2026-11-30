/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import UpperLatitudeHeightPartition
import UpperLatitudeHeightRows

noncomputable section
namespace SphericalLogEnergy.Latitude
open Finset Real Set MeasureTheory

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Normalized contribution of all circular means and the self-row products. -/
def heightCoefficient (n : ι → ℕ) (N : ℝ) (x : ι → ℝ) :=
  log 2 + N*(-1/2-∑ i, rowMass n N i * stripEntropy (x i)) -
    ∑ i, rowMass n N i * log (rowDensity N (n i) (x i))

/-- The polar density test in terms of integer counts from the nearer pole. -/
theorem odd_cap_row_density (n : ι → ℕ) {N : ℝ} (hN : 0<N) (total : (∑ i, (n i:ℝ))=N)
    (hn : ∀ i, 0<n i) (i : ι) (j : ℕ) (count : n i = 2*j+1)
    (pole : (rowPrefix n i = j^2 ∧ rowHeight n N i ≤ 1/2) ∨
      ((∑ k ∈ univ.filter (i < ·), n k) = j^2 ∧ 1-rowHeight n N i ≤ 1/2)) :
    1 ≤ rowDensity N (n i) (rowHeight n N i)^2 ∧
      rowDensity N (n i) (rowHeight n N i)^2 ≤ 8 := by
  have mid := mul_rowHeight n hN i
  have c : (n i:ℝ)=2*(j:ℝ)+1 := by exact_mod_cast count
  have bounds := polar_row_density_sq (n:=(n i:ℝ)) j hN (rowHeight_mem n hN total hn i) c (by
    rcases pole with ⟨pre,half⟩ | ⟨suf,half⟩
    · exact Or.inl ⟨half, by simpa only [pre, Nat.cast_pow] using mid⟩
    · have e := congrArg (fun k : ℕ => (k:ℝ)) (prefix_add_count_add_suffix n i)
      simp only [suf,Nat.cast_add,Nat.cast_sum,Nat.cast_pow,total] at e
      exact Or.inr ⟨half, by linarith only [mid,e]⟩)
  exact ⟨(by norm_num : (1:ℝ) ≤ 2).trans bounds.1, bounds.2⟩

/-- Sharp finite bulk quadrature with a polar overhead proportional to the
actual mass of the cap rows. The sets may have any number of components. -/
theorem height_coefficient_upper (n : ι → ℕ) {N K η : ℝ} (hN : 0<N)
    (total : (∑ i, (n i:ℝ))=N) (hn : ∀ i, 0<n i) (cap : Finset ι)
    (low : 0<K-η)
    (bulk : ∀ i ∉ cap, ∀ v ∈ Set.Ioo (rowLeft n N i) (rowLeft n N i + rowMass n N i),
        |rowDensity N (n i) v - K| ≤ η)
    (polar : ∀ i ∈ cap, 1 ≤ rowDensity N (n i) (rowHeight n N i)^2 ∧
      rowDensity N (n i) (rowHeight n N i)^2 ≤ 8) :
    let c := ∑ i ∈ cap, rowMass n N i
    heightCoefficient n N (rowHeight n N) ≤
      log 2 + (1-c)*((K+η)^2/24 - log (K-η)) + c*(2/3) := by
  classical
  let h := rowMass n N
  let a := rowLeft n N
  let x := rowHeight n N
  let B := (K+η)^2/24 - log (K-η)
  let c := ∑ i ∈ cap, h i
  let I (i : ι) := ∫ t in a i..a i+h i, stripEntropy t
  let q (i : ι) := N*(I i-h i*stripEntropy (x i))-h i*log (rowDensity N (n i) (x i))
  have mid (i : ι) : (a i + (a i+h i))/2 = x i := by dsimp [x,rowHeight,a,h]; ring
  have each (i : ι) : q i ≤ h i*B + (if i∈cap then h i else 0)*(2/3-B) := by
    obtain ⟨ha,hw,hb⟩ := row_bounds n hN total hn i
    have hab : a i<a i+h i := lt_add_of_pos_right _ hw
    by_cases hc : i∈cap
    · have den : 1 ≤ rowDensity N (n i) (x i)^2 ∧ rowDensity N (n i) (x i)^2 ≤ 8 := polar i hc
      rw [← mid i] at den
      have step := polar_row_height_upper (n:=(n i:ℝ)) hN (Nat.cast_pos.mpr (hn i)) ha hab hb
        (by dsimp [a,h,rowMass]; ring) den
      dsimp only at step
      rw [mid i, add_sub_cancel_left] at step
      simp only [if_pos hc, q, I]
      linarith only [step.1, step.2]
    · have close := bulk i hc
      have step := bulk_row_height_upper (n:=(n i:ℝ)) hN (Nat.cast_pos.mpr (hn i)) ha hab hb
        (by dsimp [a,h,rowMass]; ring) low close
      dsimp only at step
      rw [mid i, add_sub_cancel_left] at step
      simp only [if_neg hc, zero_mul, add_zero, q, I, B]
      linarith only [step.1, step.2]
  have weight : ∑ i, h i = 1 := sum_rowMass n hN total
  have capWeight : (∑ i, if i∈cap then h i else 0) = c := by simp [c]
  have integral : ∑ i, I i = -(1/2:ℝ) := sum_stripEntropy_integrals n hN total
  have exactSum : heightCoefficient n N x = log 2 + ∑ i, q i := by
    simp only [q, sum_sub_distrib, ←mul_sum, integral, heightCoefficient, h]
    ring
  rw [exactSum]
  have bound := sum_le_sum (s:=univ) (fun i _ => each i)
  rw [sum_add_distrib, ←sum_mul, ←sum_mul, weight, capWeight] at bound
  change _ ≤ log 2 + (1-c)*B + c*(2/3)
  linarith only [bound]

/-- An explicit error in the triangular height coefficient, linear in both
the allowed density deviation and the cap mass. -/
theorem height_cost_error {K η c : ℝ} (hK : 0<K) (hη : 0≤η) (small : η≤K/2)
    (cap : c ∈ Set.Icc 0 1) :
    (1-c)*((K+η)^2/24-log (K-η)) + c*(2/3) ≤
      K^2/24-log K + η*(5*K/48+2/K) + c*(2/3+|log K|) := by
  have low : 0<K-η := by linarith
  have logs := log_le_sub_one_of_pos (div_pos hK low)
  rw [log_div hK.ne' low.ne'] at logs
  have idiv : K/(K-η)-1 = η/(K-η) := by field_simp [low.ne']; ring
  rw [idiv] at logs
  have rat : η/(K-η) ≤ 2*η/K := by
    apply (div_le_div_iff₀ low hK).mpr
    nlinarith only [mul_nonneg hη (show 0≤K-2*η by linarith)]
  have ell : (K+η)^2/24-log (K-η) ≤ K^2/24-log K+η*(5*K/48+2/K) := by
    have curve : ((K+η)^2-K^2)/24 ≤ η*(5*K/48) := by
      nlinarith only [mul_nonneg hη (sub_nonneg.mpr small)]
    calc
      _ = K^2/24-log K + (((K+η)^2-K^2)/24 + (log K-log (K-η))) := by ring
      _ ≤ K^2/24-log K + (η*(5*K/48) + 2*η/K) :=
        add_le_add_right (add_le_add curve (logs.trans rat)) _
      _ = _ := by ring
  have non : 0 ≤ η*(5*K/48+2/K) := by positivity
  have bound := mul_le_mul_of_nonneg_left ell (sub_nonneg.mpr cap.2)
  have lost := mul_nonneg cap.1 non
  have cost := mul_le_mul_of_nonneg_left (le_abs_self (log K)) cap.1
  have curv := mul_nonneg cap.1 (sq_nonneg K)
  linarith only [bound,lost,cost,curv]

end SphericalLogEnergy.Latitude

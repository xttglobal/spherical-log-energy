/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import UpperLatitudeRowEnergy
import UpperLatitudeHeightSum
import Calibration

noncomputable section
namespace SphericalLogEnergy.Latitude
open Finset Real Set

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

private theorem split_log_chord {x y : ℝ} (hx : x<1) (hy : 0<y) :
    log (meanChord x y) = (log 2+log (1-x))/2 + (log 2+log y)/2 := by
  rw [meanChord, log_mul (mul_pos (by norm_num) (sqrt_pos.mpr (sub_pos.mpr hx))).ne'
    (sqrt_pos.mpr hy).ne', log_mul (by norm_num) (sqrt_pos.mpr (sub_pos.mpr hx)).ne',
    log_sqrt (sub_nonneg.mpr hx.le), log_sqrt hy.le]; ring

private theorem split_log_density {N n x : ℝ} (hN : 0<N) (hn : 0<n) (hx : x ∈ Set.Ioo 0 1) :
    log (rowDensity N n x) = log n - (log N + log x + log (1-x))/2 := by
  have hx' := sub_pos.mpr hx.2
  have h := mul_pos (mul_pos hN hx.1) hx'
  rw [rowDensity, log_div hn.ne' (sqrt_pos.mpr h).ne', log_sqrt h.le,
    log_mul (mul_pos hN hx.1).ne' hx'.ne', log_mul hN.ne' hx.1.ne']

private theorem cross_sum_by_row (m p q : ι → ℝ) :
    (∑ j, ∑ i ∈ univ.filter (· < j), m i*m j*(p i + q j)) =
    ∑ i, (m i*p i*(∑ j ∈ univ.filter (i < ·), m j) + (∑ j ∈ univ.filter (· < i), m j)*(m i*q i)) := by
  have swap : (∑ j, ∑ i ∈ univ.filter (· < j), m i*p i*m j) = ∑ i, ∑ j ∈ univ.filter (i < ·), m i*p i*m j :=
    sum_comm' (by simp)
  simp_rw [show ∀ i j, m i*m j*(p i+q j) = m i*p i*m j + m i*(m j*q j) from fun i j => by ring]
  simp only [sum_add_distrib]
  rw [swap]
  simp only [mul_sum, sum_mul]

/-- All row logarithms collapse exactly to the midpoint entropy after
background and self-energy normalization. -/
theorem meanChord_sum_normalized (n : ι → ℕ) {N : ℝ} (hN : 0<N)
    (total : (∑ i, (n i:ℝ))=N) (hn : ∀ i, 0<n i) :
    let x := rowHeight n N
    let E := (∑ i, (-(n i:ℝ)*log (n i) - (n i:ℝ)*((n i:ℝ)-1)*log (meanChord (x i) (x i)))) -
      2*∑ j, ∑ i ∈ univ.filter (· < j), (n i:ℝ)*(n j:ℝ)*log (meanChord (x i) (x j))
    (E - background*N^2 + N/2*log N)/N = heightCoefficient n N x := by
  classical
  let m (i : ι) : ℝ := n i
  let x := rowHeight n N
  let E := (∑ i, (-m i*log (m i) - m i*(m i-1)*log (meanChord (x i) (x i)))) -
    2*∑ j, ∑ i ∈ univ.filter (· < j), m i*m j*log (meanChord (x i) (x j))
  let p (i : ι) := (log 2 + log (1-x i))/2
  let q (i : ι) := (log 2 + log (x i))/2
  let C := background*N - log N/2 + log 2 - N/2
  have hx (i : ι) : x i ∈ Set.Ioo 0 1 := rowHeight_mem n hN total hn i
  have chord (i j : ι) : log (meanChord (x i) (x j)) = p i + q j :=
    split_log_chord (hx i).2 (hx j).1
  have earlier (i : ι) : ∑ j ∈ univ.filter (· < i), m j = (rowPrefix n i:ℝ) := by
    simp only [m, rowPrefix, Nat.cast_sum]
  have suffix (i : ι) : ∑ j ∈ univ.filter (i < ·), m j = N - (rowPrefix n i:ℝ) - m i := by
    have h := congrArg (fun k : ℕ => (k:ℝ)) (prefix_add_count_add_suffix n i)
    simp only [Nat.cast_add, Nat.cast_sum, total] at h
    dsimp only [m]; linarith only [h]
  have mid (i : ι) : (rowPrefix n i:ℝ) = N*x i - m i/2 := by
    change _ = N*rowHeight n N i - (n i:ℝ)/2
    linarith only [mul_rowHeight n hN i]
  have per (i : ι) :
      -m i*log (m i) - m i*(m i-1)*(p i+q i) -
        2*(m i*p i*(∑ j ∈ univ.filter (i < ·), m j)+(∑ j ∈ univ.filter (· < i), m j)*(m i*q i))
      = m i*C - N*(m i*stripEntropy (x i)) - m i*log (rowDensity N (m i) (x i)) := by
    rw [suffix, earlier, mid, split_log_density hN (Nat.cast_pos.mpr (hn i)) (hx i)]
    dsimp only [C,p,q,background,stripEntropy]; ring
  have base : E = N*C - N*(∑ i, m i*stripEntropy (x i)) -
      ∑ i, m i*log (rowDensity N (m i) (x i)) := by
    dsimp only [E]
    simp_rw [chord]
    change (∑ i, (-m i*log (m i) - m i*(m i-1)*(p i+q i))) -
      2*∑ j, ∑ i ∈ univ.filter (· < j), m i*m j*(p i+q j) = _
    rw [cross_sum_by_row, mul_sum, ←sum_sub_distrib]
    simp_rw [per]
    simp only [sum_sub_distrib, ←mul_sum, ←sum_mul, show ∑ i, m i = N from total]
  have weighted (f : ι → ℝ) : ∑ i, rowMass n N i*f i = (∑ i, m i*f i)/N := by
    rw [sum_div]
    exact sum_congr rfl fun i _ => by dsimp only [rowMass,m]; ring
  change (E - background*N^2 + N/2*log N)/N = heightCoefficient n N x
  rw [base, heightCoefficient, weighted, weighted]
  dsimp only [C,m]
  field_simp [hN.ne']; ring

end SphericalLogEnergy.Latitude

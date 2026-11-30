/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import UpperLatitudeMidpoint

noncomputable section
namespace SphericalLogEnergy.Latitude
open Real Set MeasureTheory

/-- Ring multiplicity in units of the local equal-area spacing. -/
def rowDensity (N n x : ℝ) := n / sqrt (N*x*(1-x))

theorem rowDensity_sq {N : ℝ} (n : ℝ) {x : ℝ} (hN : 0 < N) (hx : x ∈ Ioo 0 1) :
    rowDensity N n x ^ 2 = n^2/(N*x*(1-x)) := by
  rw [rowDensity, div_pow, sq_sqrt (mul_nonneg (mul_nonneg hN.le hx.1.le) (sub_nonneg.mpr hx.2.le))]

/-- A density bound throughout the strip controls the sharp midpoint remainder.
The logarithmic saving uses the density at the strip midpoint. -/
theorem bulk_row_height_upper {a b N n K η : ℝ} (hN : 0 < N) (hn : 0 < n)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (width : b-a = n/N)
    (low : 0 < K-η) (close : ∀ v ∈ Ioo a b, |rowDensity N n v - K| ≤ η) :
    let x := (a+b)/2
    N*((∫ t in a..b, stripEntropy t) - (b-a)*stripEntropy x) ≤ (b-a)*(K+η)^2/24 ∧
      -(b-a)*log (rowDensity N n x) ≤ -(b-a)*log (K-η) := by
  dsimp only
  have w : (b-a)*N=n := (eq_div_iff hN.ne').mp width
  have curvature (v : ℝ) (hv : v ∈ Ioo a b) :
      1/(v*(1-v)) ≤ (K+η)^2 * N / n^2 := by
    have h0 := ha.trans_lt hv.1
    have h1 := hv.2.trans_le hb
    have dn : 0 ≤ rowDensity N n v := div_nonneg hn.le (sqrt_nonneg _)
    have h := (abs_le.mp (close v hv)).2
    have hs := sq_le_sq' (by linarith : -(K+η) ≤ rowDensity N n v) (by linarith : rowDensity N n v ≤ K+η)
    rw [rowDensity_sq n hN ⟨h0,h1⟩] at hs
    have pos := mul_pos h0 (sub_pos.mpr h1)
    have aux := (div_le_iff₀ (mul_pos (mul_pos hN h0) (sub_pos.mpr h1))).mp hs
    apply (div_le_div_iff₀ pos (sq_pos_of_pos hn)).mpr
    linarith only [aux]
  have quad := mul_le_mul_of_nonneg_left (strip_midpoint_upper_of_curvature ha hab.le hb curvature) hN.le
  constructor
  · apply quad.trans_eq
    rw [←w]; field_simp [hN.ne', (sub_pos.mpr hab).ne']
  · have h := (abs_le.mp (close ((a+b)/2) ⟨by linarith, by linarith⟩)).1
    exact mul_le_mul_of_nonpos_left (log_le_log low (by linarith)) (by linarith)

/-- Odd polar counts follow consecutive square cumulative counts.  The same
bound holds at the reflected pole. -/
theorem polar_row_density_sq {N n x : ℝ} (j : ℕ) (hN : 0 < N) (hx : x ∈ Ioo 0 1)
    (count : n = 2*(j:ℝ)+1)
    (pole : (x ≤ 1/2 ∧ N*x = (j:ℝ)^2+n/2) ∨
      (1-x ≤ 1/2 ∧ N*(1-x) = (j:ℝ)^2+n/2)) :
    2 ≤ rowDensity N n x ^ 2 ∧ rowDensity N n x ^ 2 ≤ 8 := by
  rw [rowDensity_sq n hN hx]
  have side (z : ℝ) (hz : 0<z) (half : z ≤ 1/2) (mid : N*z=(j:ℝ)^2+n/2) :
      2 ≤ n^2/(N*z*(1-z)) ∧ n^2/(N*z*(1-z)) ≤ 8 := by
    have hpos := mul_pos (mul_pos hN hz) (by linarith : 0<1-z)
    rw [le_div_iff₀ hpos,div_le_iff₀ hpos]
    have mpos : 0 ≤ N*z := (mul_pos hN hz).le
    have upper := mul_le_mul_of_nonneg_left (by linarith : 1-z ≤ 1) mpos
    have lower := mul_le_mul_of_nonneg_left (by linarith : (1:ℝ)/2 ≤ 1-z) mpos
    rw [mid] at upper lower ⊢
    subst n
    constructor <;> nlinarith [sq_nonneg (j:ℝ), Nat.cast_nonneg (α:=ℝ) j]
  rcases pole with ⟨half,mid⟩ | ⟨half,mid⟩
  · exact side x hx.1 half mid
  · simpa only [sub_sub_cancel, mul_right_comm N (1-x) x] using
      side (1-x) (sub_pos.mpr hx.2) half mid

/-- The density test suffices even for a row touching an endpoint. -/
theorem polar_row_height_upper {a b N n : ℝ} (hN : 0<N) (hn : 0<n)
    (ha : 0≤a) (hab : a<b) (hb : b≤1) (width : b-a=n/N)
    (density : let x := (a+b)/2
      1 ≤ rowDensity N n x ^ 2 ∧ rowDensity N n x ^ 2 ≤ 8) :
    let x := (a+b)/2
    N*((∫ t in a..b, stripEntropy t) - (b-a)*stripEntropy x) ≤ (b-a)*(2/3) ∧
      -(b-a)*log (rowDensity N n x) ≤ 0 := by
  let x := (a+b)/2
  have hx : x ∈ Ioo 0 1 := ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
  have w := (eq_div_iff hN.ne').mp width
  change 1 ≤ rowDensity N n x ^ 2 ∧ rowDensity N n x ^ 2 ≤ 8 at density
  constructor
  · have q := mul_le_mul_of_nonneg_left (polar_midpoint_upper ha hab hb) hN.le
    apply q.trans
    change N*((b-a)^3/(12*x*(1-x))) ≤ _
    have eq : N*((b-a)^3/(12*x*(1-x))) = (b-a)*rowDensity N n x ^ 2/12 := by
      rw [rowDensity_sq n hN hx, ←w]
      field_simp [hN.ne', hx.1.ne', (sub_pos.mpr hx.2).ne']
    rw [eq]
    linarith only [mul_le_mul_of_nonneg_left density.2 (sub_nonneg.mpr hab.le)]
  · have d0 : 0 ≤ rowDensity N n x := div_nonneg hn.le (sqrt_nonneg _)
    have d1 : 1 ≤ rowDensity N n x := by nlinarith only [density.1,d0]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (log_nonneg d1)

end SphericalLogEnergy.Latitude

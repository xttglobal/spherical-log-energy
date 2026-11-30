/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EnergyMinimum
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section

namespace SphericalLogEnergy

open Finset Metric Set
open scoped Topology

private theorem chartFactor (p y : Point) :
    ∃ c : ℝ, 0 < c ∧ ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ z, dist (chartPoint p z) y = c * ‖f z‖ / chartScale z := by
  by_cases h : y = p
  · exact ⟨2, by norm_num, fun _ => 1, differentiable_const _, fun z => by
      simp [h, chartPoint_dist_pole]⟩
  · obtain ⟨w, rfl⟩ := exists_chartPoint p y h
    exact ⟨2 / chartScale w, div_pos (by norm_num) (chartScale_pos w), (· - w),
      differentiable_id.sub_const _, fun z => by rw [chartPoint_dist]; ring⟩

/-- In the chart with the fixed neighbour at zero, a row has a factor z.
The remaining numerator is an entire function. A site at the projection pole
has a constant numerator. -/
private theorem row_chart {N : ℕ} (X : Configuration N) (i j : Fin N) (hij : i ≠ j) :
    ∃ c : ℝ, 0 < c ∧ ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ z,
      rowProduct X i (chartPoint (-X j) z) =
        c * ‖z‖ * ‖f z‖ / chartScale z ^ (N - 1) := by
  classical
  let p := -X j
  let s := (univ.erase i).erase j
  choose c hc f hf he using fun k => chartFactor p (X k)
  refine ⟨2 * ∏ k ∈ s, c k, mul_pos (by norm_num) (prod_pos fun _ _ => hc _),
    fun z => ∏ k ∈ s, f k z, Differentiable.fun_finsetProd fun k _ => hf k, ?_⟩
  intro z
  have h0 : chartPoint p 0 = X j := by simp [p, chartPoint_zero]
  have hd : dist (chartPoint p z) (X j) = 2 * ‖z‖ / chartScale z := by
    rw [← h0, chartPoint_dist]; simp [chartScale]; ring
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm, mem_univ _⟩
  have hn : s.card + 1 = N - 1 := by
    simp [s, card_erase_of_mem hj, card_erase_of_mem (mem_univ i)]
    have := i.isLt
    have := j.isLt
    have hij' : i.val ≠ j.val := hij ∘ Fin.ext
    omega
  rw [rowProduct, ← mul_prod_erase _ _ hj]
  change dist (chartPoint p z) (X j) * (∏ k ∈ s, dist (chartPoint p z) (X k)) = _
  rw [hd]
  simp_rw [he _ z]
  rw [prod_div_distrib, prod_mul_distrib, prod_const, Complex.norm_prod, ← hn, pow_succ]
  ring

/-- Taking the maximum modulus on larger circles gives a right-hand maximum
of s/(1+s)^k at s = ‖z‖². Differentiating gives the sharp separation. -/
private theorem radial_bound {z : ℂ} {k : ℕ} (hk : 0 < k)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hpos : 0 < ‖z‖ * ‖f z‖)
    (hmax : ∀ w, ‖w‖ * ‖f w‖ / chartScale w ^ k ≤ ‖z‖ * ‖f z‖ / chartScale z ^ k) :
    1 + ‖z‖ ^ 2 ≤ k * ‖z‖ ^ 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let s := ‖z‖ ^ 2
  have hnorm : 0 < ‖f z‖ := pos_of_mul_pos_right hpos (norm_nonneg _)
  have hr : 0 < ‖z‖ := pos_of_mul_pos_left hpos (norm_nonneg _)
  have circ (t : ℝ) (ht : s ≤ t) :
      t * (1+s) ^ (n+1) ≤ s * (1+t) ^ (n+1) := by
    have ht0 : 0 < t := (sq_pos_of_pos hr).trans_le ht
    let r := Real.sqrt t
    have hr0 : 0 < r := Real.sqrt_pos.mpr ht0
    obtain ⟨w, hw, hfw⟩ := Complex.exists_mem_frontier_isMaxOn_norm
      (isBounded_ball (x := (0:ℂ)) (r := r)) (nonempty_ball.mpr hr0)
      (hf.diffContOnCl (s := ball 0 r))
    rw [frontier_ball 0 hr0.ne', mem_sphere_zero_iff_norm] at hw
    have hz : z ∈ closure (ball (0:ℂ) r) := by
      rw [closure_ball 0 hr0.ne', mem_closedBall_zero_iff]
      exact Real.le_sqrt_of_sq_le ht
    have h := hmax w
    rw [div_le_div_iff₀ (pow_pos (chartScale_pos _) _) (pow_pos (chartScale_pos _) _)] at h
    have hwpos := chartScale_pos w
    have hzpos := chartScale_pos z
    have h1 : ‖w‖ * chartScale z ^ (n+1) ≤ ‖z‖ * chartScale w ^ (n+1) := by
      apply (mul_le_mul_iff_left₀ hnorm).mp
      calc
        _ ≤ (‖w‖ * chartScale z ^ (n+1)) * ‖f w‖ :=
          mul_le_mul_of_nonneg_left (hfw hz) (by positivity)
        _ ≤ _ := by simpa only [Nat.succ_eq_add_one, mul_comm, mul_left_comm, mul_assoc] using h
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ ‖w‖ * chartScale z ^ (n+1)) h1 2
    rw [mul_pow, mul_pow, pow_right_comm (chartScale z), pow_right_comm (chartScale w),
      chartScale_sq, chartScale_sq, hw, Real.sq_sqrt ht0.le] at hsq
    exact hsq
  let g (t : ℝ) := s * (1+t)^(n+1) - t * (1+s)^(n+1)
  have hmin : IsMinOn g (Ici s) s := by intro t ht; dsimp [g]; linarith [circ t ht]
  have hd : HasDerivAt g (s * (((n:ℝ)+1) * (1+s)^n) - (1+s)^(n+1)) s := by
    simpa [g, Pi.sub_def] using (((((hasDerivAt_id s).const_add 1).pow (n+1)).const_mul s).sub
      ((hasDerivAt_id s).mul_const ((1+s)^(n+1))))
  have hcone : (1:ℝ) ∈ posTangentConeAt (Ici s) s :=
    mem_posTangentConeAt_of_segment_subset ((convex_Ici _).segment_subset (self_mem_Ici) (by simp))
  have hn := hmin.localize.hasFDerivWithinAt_nonneg hd.hasFDerivAt.hasFDerivWithinAt hcone
  have hn' : 0 ≤ s * (((n:ℝ)+1) * (1+s)^n) - (1+s)^(n+1) := by simpa using hn
  have hs : 0 < (1+s)^n := by dsimp [s]; positivity
  apply (mul_le_mul_iff_left₀ hs).mp
  rw [pow_succ] at hn'
  push_cast
  dsimp [s] at *
  linarith only [hn']

theorem minimizer_separation {N : ℕ} (hN : 3 ≤ N) {X : Configuration N} (hm : IsMinimizer X) :
    Separated X (2 / Real.sqrt ((N:ℝ) - 1)) := by
  intro i j hij
  let p := -X j
  have hNr : (3:ℝ) ≤ N := by exact_mod_cast hN
  have hnk : (0:ℝ) < (N:ℝ) - 1 := by linarith
  have hd : 0 < Real.sqrt ((N:ℝ)-1) := Real.sqrt_pos.mpr hnk
  have h0 : chartPoint p 0 = X j := by simp [p, chartPoint_zero]
  by_cases hp : X i = p
  · rw [hp, ← h0, dist_comm, chartPoint_dist_pole]
    simp [chartScale]
    apply (div_le_iff₀ hd).mpr
    have : (1:ℝ) ≤ Real.sqrt ((N:ℝ)-1) := Real.le_sqrt_of_sq_le (by linarith)
    linarith
  obtain ⟨z, hz⟩ := exists_chartPoint p (X i) hp
  obtain ⟨c, hc, f, hf, he⟩ := row_chart X i j hij
  have hr := hm.rowProduct_max i
  have hpz : 0 < rowProduct X i (X i) := prod_pos fun k hk =>
    dist_pos.mpr (hm.1.ne (ne_of_mem_erase hk).symm)
  rw [← hz, he] at hpz
  have hpos : 0 < ‖z‖ * ‖f z‖ := by
    have h := (div_pos_iff_of_pos_right (pow_pos (chartScale_pos z) (N-1))).1 hpz
    rwa [mul_assoc, mul_pos_iff_of_pos_left hc] at h
  have h := radial_bound (k := N-1) (by omega) hf hpos (fun w => by
    have h := hr (chartPoint p w)
    rw [← hz, he, he] at h
    apply (mul_le_mul_iff_right₀ hc).mp
    simpa only [← mul_div_assoc, ← mul_assoc] using h)
  rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at h
  rw [← hz, ← h0, chartPoint_dist]
  simp only [sub_zero, chartScale, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero,
    Real.sqrt_one, mul_one]
  have hsq := Real.sq_sqrt hnk.le
  have hs := chartScale_sq z
  have hp := chartScale_pos z
  change _ ≤ 2 / chartScale z * ‖z‖
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hd hp]
  have hprod : chartScale z ≤ ‖z‖ * Real.sqrt ((N:ℝ)-1) := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [mul_pow, hsq, hs]
    linarith
  linarith

end SphericalLogEnergy

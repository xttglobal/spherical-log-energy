/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CosineTail
import Mathlib.Analysis.Calculus.Deriv.Pow

noncomputable section
namespace SphericalLogEnergy.Sector
open Finset Complex
open scoped Topology

private def slopeTerm (n : ℕ) (z : ℂ) := (n:ℂ)*z^(n-1)/(2*n).factorial

private theorem slope_bound (z : ℂ) (hz : ‖z‖ ≤ 8) (n : ℕ) :
    ‖slopeTerm (n+13) z‖ ≤ (13*‖z‖^12/(Nat.factorial 26:ℝ))*(1/2)^n := by
  have h₁ (k : ℕ) : k+13 ≤ 13*2^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      nlinarith
  have hnum : ((n+13:ℕ):ℝ) ≤ 13*2^n := by exact_mod_cast h₁ n
  have hden : (Nat.factorial 26:ℝ)*32^n ≤ (2*(n+13)).factorial := by exact_mod_cast factorial_tail n
  rw [slopeTerm,norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast,norm_pow,
    show n+13-1 = n+12 by omega,pow_add]
  calc
    _ ≤ ((13*(2:ℝ)^n)*(8^n*‖z‖^12))/((Nat.factorial 26:ℝ)*32^n) := by gcongr
    _ = (13*‖z‖^12/(Nat.factorial 26:ℝ))*((2:ℝ)*8/32)^n := by rw [div_pow,mul_pow]; ring
    _ = _ := by norm_num

private theorem tail_eq (z : ℂ) (hz : ‖z‖ ≤ 8) :
    (∑' n : ℕ, cosineTerm (n+13) z) = cosineSum z-cosinePart z := by
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num : (1/4:ℝ)<1)).mul_left (‖z‖^13/(Nat.factorial 26:ℝ))
  have hs := Summable.of_norm_bounded hg.summable (term_tail_bound z hz)
  have ht := (summable_nat_add_iff (f := fun n => cosineTerm n z) 13).mp hs
  exact ((hasSum_nat_add_iff' (f := fun n => cosineTerm n z) 13).mpr ht.hasSum).tsum_eq

/-- Uniform derivative bound for the entire edge factor after thirteen terms. -/
theorem cosineSum_derivative_tail {z : ℂ} (hz : ‖z‖ < 8) :
    ‖deriv (fun t => cosineSum t-cosinePart t) z‖ ≤ 26*‖z‖^12/(Nat.factorial 26:ℝ) := by
  let B := Metric.ball (0:ℂ) 8
  have hB {y : ℂ} (hy : y ∈ B) : ‖y‖ ≤ 8 := by
    exact le_of_lt (by simpa [B,Metric.mem_ball] using hy)
  have hzB : z ∈ B := by simpa [B,Metric.mem_ball] using hz
  let g (n : ℕ) (y : ℂ) := cosineTerm (n+13) y
  have hg (n : ℕ) (y : ℂ) (_ : y ∈ B) : HasDerivAt (g n) (slopeTerm (n+13) y) y := by
    simpa only [g,cosineTerm,slopeTerm,id_eq,mul_one] using
      (hasDerivAt_pow (n+13) y).div_const ((2*(n+13)).factorial:ℂ)
  have hu := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ)<1)).mul_left (13*8^12/(Nat.factorial 26:ℝ))
  have hb (n : ℕ) (y : ℂ) (hy : y ∈ B) :
      ‖slopeTerm (n+13) y‖ ≤ (13*8^12/(Nat.factorial 26:ℝ))*(1/2)^n := by
    apply (slope_bound y (hB hy) n).trans
    gcongr
    exact hB hy
  have h₀ : Summable (fun n => g n 0) := by
    have h (n : ℕ) : g n 0 = 0 := by
      unfold g cosineTerm
      rw [zero_pow (by omega : n+13 ≠ 0),zero_div]
    simpa only [h] using (summable_zero : Summable (fun _ : ℕ => (0:ℂ)))
  have HD := hasDerivAt_tsum_of_isPreconnected hu.summable Metric.isOpen_ball
    (convex_ball (0:ℂ) (8:ℝ)).isPreconnected hg hb (Metric.mem_ball_self (by norm_num)) h₀ hzB
  have hEq : (fun t => ∑' n, g n t) =ᶠ[𝓝 z] (fun t => cosineSum t-cosinePart t) :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hzB) (fun y hy => tail_eq y (hB hy))
  rw [← hEq.deriv_eq,HD.deriv]
  have hg' := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)).mul_left (13*‖z‖^12/(Nat.factorial 26:ℝ))
  have hs := Summable.of_norm_bounded hg'.summable (slope_bound z hz.le)
  exact (hs.hasSum.norm_le_of_bounded hg' (slope_bound z hz.le)).trans_eq (by ring)

end SphericalLogEnergy.Sector

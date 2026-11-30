/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import UpperLatitudePressure
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
namespace SphericalLogEnergy.Latitude
open Real Filter Finset Set
open scoped Topology

/-- Logarithmic correction at row separation k and squared aspect divided by two. -/
def rowTrace (k : ℕ) (a : ℝ) := log (1-(-1:ℝ)^k*exp (-(k:ℝ)*a))
def rowWeight (k : ℕ) := 2*(k:ℝ)*exp (-(k:ℝ))

private theorem exponent_bound {k : ℕ} (hk : 1≤k) {a : ℝ} (ha : 1≤a) :
    exp (-(k:ℝ)*a) ≤ exp (-(k:ℝ)) ∧ exp (-(k:ℝ)) ≤ 1/2 := by
  have k1 : (1:ℝ)≤k := by exact_mod_cast hk
  refine ⟨exp_le_exp.mpr (by nlinarith [mul_nonneg (show (0:ℝ)≤k by positivity) (sub_nonneg.mpr ha)]),
    (exp_le_exp.mpr (show -(k:ℝ) ≤ -1 by linarith)).trans ?_⟩
  rw [exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (1:ℝ)])

theorem rowTrace_lipschitz {k : ℕ} (hk : 1≤k) {a b : ℝ} (ha : 1≤a) (hb : 1≤b) :
    |rowTrace k a-rowTrace k b| ≤ rowWeight k*|a-b| := by
  let d := fun x : ℝ => 1-(-1:ℝ)^k*exp (-(k:ℝ)*x)
  let v := fun x : ℝ => ((-1:ℝ)^k * ((k:ℝ)*exp (-(k:ℝ)*x)))/d x
  have non (x : ℝ) (hx : 1≤x) : 1/2 ≤ d x := by
    have h := exponent_bound hk hx
    have m : (-1:ℝ)^k ≤ 1 := (le_abs_self _).trans_eq (by simp)
    have := mul_le_mul_of_nonneg_right m (exp_pos (-(k:ℝ)*x)).le
    dsimp only [d]; linarith
  have der (x : ℝ) (hx : 1≤x) : HasDerivAt (rowTrace k) (v x) x := by
    have pos : d x ≠ 0 := by linarith [non x hx]
    have de := ((hasDerivAt_id x).const_mul (-(k:ℝ))).exp
    have h := ((de.const_mul ((-1:ℝ)^k)).const_sub 1).log pos
    apply h.congr_deriv
    dsimp only [v,d,id_eq]; ring
  have bd (x : ℝ) (hx : 1≤x) : ‖v x‖ ≤ rowWeight k := by
    have h := exponent_bound hk hx
    have pos : 0 < d x := by linarith [non x hx]
    simp only [v,Real.norm_eq_abs,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
      abs_of_nonneg (Nat.cast_nonneg k : 0≤(k:ℝ)),abs_of_pos (exp_pos _),abs_of_pos pos]
    apply (div_le_iff₀ pos).mpr
    have h₁ := mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg k)
    have h₂ := mul_le_mul_of_nonneg_left (non x hx) (mul_nonneg (Nat.cast_nonneg k) (exp_pos (-(k:ℝ))).le)
    dsimp only [rowWeight]; nlinarith only [h₁,h₂]
  exact (convex_Ici (1:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (der x hx).hasDerivWithinAt) bd hb ha

theorem summable_rowWeight : Summable rowWeight := by
  have r : ‖exp (-1)‖ < 1 := by rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]; simpa using (exp_lt_one_iff.mpr (show (-1:ℝ)<0 by norm_num))
  have h := (summable_norm_pow_mul_geometric_of_norm_lt_one 1 r).mul_left (2:ℝ)
  apply h.congr
  intro k
  simp only [rowWeight,pow_one,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Nat.cast_nonneg k : 0≤(k:ℝ)),
    abs_pow,abs_of_pos (exp_pos _),←exp_nat_mul]
  ring_nf

theorem rowTrace_at_triangular (k : ℕ) : rowTrace k (latitudeDensity^2/2) = log (1-Triangular.nome^k) := by
  rw [rowTrace,←staggered_nome,neg_eq_neg_one_mul (exp _),mul_pow,←exp_nat_mul]
  congr 3
  ring

/-- A whole triangular array of aspect errors is paid once per row. Its
bound is independent of the number of rows in the run. -/
theorem staggered_run_error (m : ℕ) {δ : ℝ} (hd : 0 ≤ δ) (a : ℕ → ℕ → ℝ)
    (ad : ∀ j ∈ range m, ∀ s ∈ range j, 1≤a j s ∧ |a j s-latitudeDensity^2/2| ≤ δ) :
    |(∑ j ∈ range m, ∑ s ∈ range j, rowTrace (s+1) (a j s)) -
      (∑ j ∈ range m, ∑ s ∈ range j, log (1-Triangular.nome^(s+1)))| ≤
      m * δ * (∑' k, rowWeight k) := by
  have ref : 1 ≤ latitudeDensity^2/2 := by
    rw [latitudeDensity_sq]
    nlinarith [pi_gt_three,sq_sqrt (by norm_num : (0:ℝ)≤3),sqrt_nonneg (3:ℝ),
      mul_le_mul_of_nonneg_right pi_gt_three.le (sqrt_nonneg (3:ℝ))]
  rw [←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j ∈ range m, δ * (∑' k, rowWeight k) := by
      refine sum_le_sum fun j hj => ?_
      rw [←sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ s ∈ range j, δ * rowWeight (s+1) := by
          refine sum_le_sum fun s hs => ?_
          rw [←rowTrace_at_triangular]
          exact (rowTrace_lipschitz (by omega) (ad j hj s hs).1 ref).trans
            (by rw [mul_comm δ]; exact mul_le_mul_of_nonneg_left (ad j hj s hs).2 (by dsimp [rowWeight]; positivity))
        _ ≤ _ := by
          rw [←mul_sum]
          apply mul_le_mul_of_nonneg_left _ hd
          have pos (s : ℕ) : 0≤rowWeight s := by unfold rowWeight; positivity
          have sh := sum_range_succ' rowWeight j
          have b := summable_rowWeight.sum_le_tsum (range (j+1)) (fun k _ => pos k)
          rw [sh] at b
          linarith [pos 0]
    _ = _ := by simp; ring

end SphericalLogEnergy.Latitude

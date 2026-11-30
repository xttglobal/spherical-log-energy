/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussQuadrature

noncomputable section

namespace SphericalLogEnergy.Gauss
open Polynomial Finset Set MeasureTheory

theorem node_in_unit_interval (i : Fin 96) : node i ∈ Icc (-1:ℝ) 1 := by
  obtain ⟨_,_,_,hz,hd⟩ := of_decide_eq_true (all_nodes_enclosed i)
  obtain ⟨⟨hl,hh⟩,_⟩ := root_spec i
  have hD : 0 < (denominator:ℝ) := by norm_num [denominator]
  have ht0 := (div_nonneg (show 0 ≤ (data[i.val]!.shiftedNumerator:ℝ) by exact_mod_cast hz) hD.le).trans hl
  have ht1 : root i ≤ 1 := hh.trans <| (div_le_one hD).mpr (by exact_mod_cast hd)
  unfold node
  constructor <;> linarith

theorem sum_weights : ∑ i : Fin 96, weight i = 2 := by
  have h := exact_degree_191 (p := (1:ℝ[X])) (by simp)
  norm_num at h
  linarith

theorem quadrature_complex_monomial {k : ℕ} (hk : k ≤ 191) :
    (∫ x in (-1:ℝ)..1, (x:ℂ)^k) = ∑ i : Fin 96, (weight i:ℂ)*(node i:ℂ)^k := by
  have h := exact_degree_191 (p := (X:ℝ[X])^k) (by simpa using hk)
  simp only [eval_pow, eval_X] at h
  have hc := congrArg Complex.ofReal h
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
    ← intervalIntegral.integral_ofReal] using hc

theorem quadrature_complex_polynomial (c : ℕ → ℂ) :
    (∫ x in (-1:ℝ)..1, ∑ k ∈ range 192, c k*(x:ℂ)^k) =
    ∑ i : Fin 96, (weight i:ℂ)*(∑ k ∈ range 192, c k*(node i:ℂ)^k) := by
  rw [intervalIntegral.integral_finsetSum (fun k _ => (by fun_prop : Continuous
    (fun x : ℝ => c k*(x:ℂ)^k)).intervalIntegrable ..)]
  simp_rw [intervalIntegral.integral_const_mul, mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin 96)))]
  apply sum_congr rfl
  intro k hk
  rw [quadrature_complex_monomial (show k ≤ 191 by have := mem_range.mp hk; omega), mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem quadrature_error_of_polynomial (f : ℝ → ℂ)
    (hf : IntervalIntegrable f volume (-1) 1) (c : ℕ → ℂ) {δ : ℝ}
    (hweight : ∀ i, 0 ≤ weight i)
    (herr : ∀ x ∈ Icc (-1:ℝ) 1, ‖f x - ∑ k ∈ range 192, c k*(x:ℂ)^k‖ ≤ δ) :
    ‖(∫ x in (-1:ℝ)..1, f x) - ∑ i, (weight i:ℂ)*f (node i)‖ ≤ 4*δ := by
  let p := fun x : ℝ => ∑ k ∈ range 192, c k*(x:ℂ)^k
  have hp : Continuous p := by dsimp only [p]; fun_prop
  have hi : ‖∫ x in (-1:ℝ)..1, f x-p x‖ ≤ 2*δ := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (-1:ℝ)) (b := 1) (f := fun x => f x-p x) (C := δ) (fun x hx =>
        herr x (by simpa [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] using Ioc_subset_Icc_self hx))
    convert h using 1 <;> norm_num <;> ring
  have hn : ‖∑ i, (weight i:ℂ)*(f (node i)-p (node i))‖ ≤ 2*δ := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ i : Fin 96, weight i*δ := sum_le_sum fun i _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hweight i)]
        exact mul_le_mul_of_nonneg_left (herr _ (node_in_unit_interval i)) (hweight i)
      _ = _ := by rw [← sum_mul, sum_weights]
  have he := quadrature_complex_polynomial c
  change (∫ x in (-1:ℝ)..1, p x) = ∑ i, (weight i:ℂ)*p (node i) at he
  rw [intervalIntegral.integral_sub hf (hp.intervalIntegrable ..), he] at hi
  simp only [mul_sub, sum_sub_distrib] at hn
  have ht := dist_triangle (∫ x in (-1:ℝ)..1, f x) (∑ i, (weight i:ℂ)*p (node i))
    (∑ i, (weight i:ℂ)*f (node i))
  simp only [dist_eq_norm] at ht
  rw [norm_sub_rev (∑ i, (weight i:ℂ)*p (node i))] at ht
  linarith

theorem bernstein_error_constant :
    (8 * 10^6 * (13/10) / ((13/10)-1) * (10/13)^192 : ℝ) < 4.600325 / 10^15 := by norm_num

end SphericalLogEnergy.Gauss

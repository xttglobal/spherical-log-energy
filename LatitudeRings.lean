/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphereChart
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.JensenFormula

noncomputable section
namespace SphericalLogEnergy.Latitude
open Finset Polynomial Real

def ringPoint (p : Point) (z ζ : ℂ) (j : ℕ) := chartPoint p (ζ^j*z)

private theorem scale_rotate {ζ : ℂ} {n : ℕ} (hn : 0 < n)
    (hζ : IsPrimitiveRoot ζ n) (z : ℂ) (j : ℕ) : chartScale (ζ^j*z) = chartScale z := by
  simp [chartScale,norm_mul,norm_pow,hζ.norm'_eq_one hn.ne']

theorem ring_product {ζ : ℂ} {n : ℕ} (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (z w : ℂ) :
    (∏ j ∈ range n,(w-ζ^j*z)) = w^n-z^n := by
  have h := congrArg (Polynomial.eval w) (X_pow_sub_C_eq_prod hζ hn (rfl : z^n = z^n))
  simpa only [eval_sub,eval_pow,eval_X,eval_C,eval_prod] using h.symm

/-- Product of the physical chord distances from a point to a regular latitude ring. -/
theorem ring_chord_product {ζ : ℂ} {n : ℕ} (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n)
    (p : Point) (z w : ℂ) :
    (∏ j ∈ range n,dist (chartPoint p w) (ringPoint p z ζ j)) =
      (2/(chartScale w*chartScale z))^n*‖w^n-z^n‖ := by
  simp only [ringPoint,chartPoint_dist,scale_rotate hn hζ,prod_mul_distrib,prod_const,card_range,
    ← norm_prod,ring_product hn hζ]

private theorem ring_derivative_product {ζ : ℂ} {n : ℕ} (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n)
    (z : ℂ) (i : Fin n) :
    (∏ j ∈ (range n).erase i.val, (ζ^i.val*z-ζ^j*z)) =
      (n:ℂ)*(ζ^i.val*z)^(n-1) := by
  let a := ζ^i.val*z
  let f (j : ℕ) : ℂ[X] := X-C (ζ^j*z)
  have hi : i.val ∈ range n := mem_range.mpr i.isLt
  have hp : X^n-C (z^n) = (X-C a)*∏ j ∈ (range n).erase i.val,f j := by
    rw [X_pow_sub_C_eq_prod hζ hn (rfl : z^n=z^n)]
    exact (mul_prod_erase _ f hi).symm
  have hd := congrArg (fun q : ℂ[X] => q.derivative.eval a) hp
  simpa only [derivative_sub,derivative_mul,derivative_X,derivative_C,derivative_X_pow,eval_sub,
    eval_add,eval_mul,eval_C,eval_X,eval_one,eval_zero,eval_pow,eval_natCast,eval_prod,f,a,
    sub_self,sub_zero,zero_mul,one_mul,add_zero] using hd.symm

/-- The occupied point is omitted from its own ring's distance product. -/
theorem ring_self_chord_product {ζ : ℂ} {n : ℕ} (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n)
    (p : Point) (z : ℂ) (i : Fin n) :
    (∏ j ∈ (range n).erase i.val,dist (ringPoint p z ζ i.val) (ringPoint p z ζ j)) =
      (2/(chartScale z*chartScale z))^(n-1)*((n:ℝ)*‖z‖^(n-1)) := by
  simp only [ringPoint,chartPoint_dist,scale_rotate hn hζ,prod_mul_distrib,prod_const,
    card_erase_of_mem (mem_range.mpr i.isLt),card_range,← norm_prod,ring_derivative_product hn hζ,
    norm_mul,norm_pow,Complex.norm_natCast,hζ.norm'_eq_one hn.ne',one_pow,one_mul]

/-- A random relative phase between two distinct rings has zero mean correction after factoring
out the larger radius. The assertion also holds for block rotations of several rings. -/
theorem circleAverage_log_correction {c : ℂ} (hc : ‖c‖ < 1) :
    circleAverage (fun w : ℂ => log ‖1-c*w‖) 0 1 = 0 := by
  have ha : AnalyticOnNhd ℂ (fun w : ℂ => 1-c*w) (Metric.closedBall 0 |(1:ℝ)|) :=
    analyticOnNhd_const.sub (analyticOnNhd_const.mul analyticOnNhd_id)
  rw [ha.circleAverage_log_norm_of_ne_zero]
  · simp
  · intro w hw he
    have hw' : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hw
    have hh : ‖c*w‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg c) hw').trans_lt hc
    rw [← sub_eq_zero.mp he,norm_one] at hh
    exact lt_irrefl _ hh

end SphericalLogEnergy.Latitude

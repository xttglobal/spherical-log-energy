/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussianNodes
import GaussMoments
import Mathlib.LinearAlgebra.Lagrange

noncomputable section

namespace SphericalLogEnergy.Gauss

open Polynomial Finset Set MeasureTheory
open scoped BigOperators

def shiftedWeight (i : Fin 96) : ℝ := ∫ x in (0:ℝ)..1, (Lagrange.basis univ root i).eval x

private theorem interpolate_exact {p : ℝ[X]} (hp : p.degree < 96) :
    ∫ x in (0:ℝ)..1, p.eval x = ∑ i, shiftedWeight i * p.eval (root i) := by
  have h := Lagrange.eq_interpolate (s := (univ : Finset (Fin 96))) root_strictAnti.injective.injOn
    (f := p) (by simpa using hp)
  have he (x : ℝ) : p.eval x = ∑ i, p.eval (root i) * (Lagrange.basis univ root i).eval x := by
    conv_lhs => rw [h]
    simp [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  rw [intervalIntegral.integral_congr (fun x _ => he x)]
  rw [intervalIntegral.integral_finsetSum (fun i _ => (by fun_prop : Continuous
    (fun x : ℝ => p.eval (root i) * (Lagrange.basis univ root i).eval x)).intervalIntegrable ..)]
  simp [intervalIntegral.integral_const_mul, shiftedWeight, mul_comm]

theorem shifted_exact {p : ℝ[X]} (hp : p.natDegree ≤ 191) :
    ∫ x in (0:ℝ)..1, p.eval x = ∑ i, shiftedWeight i * p.eval (root i) := by
  by_cases hq : p / legendre = 0
  · apply interpolate_exact
    simpa using (Polynomial.div_eq_zero_iff legendre_ne_zero).mp hq
  have hpne : p ≠ 0 := fun h => hq (by simp [h])
  have hdeg := degree_add_div legendre_ne_zero <|
    le_of_not_gt (mt (Polynomial.div_eq_zero_iff legendre_ne_zero).mpr hq)
  rw [degree_legendre, degree_eq_natDegree hq, degree_eq_natDegree hpne] at hdeg
  have hNat : 96 + (p / legendre).natDegree = p.natDegree := by exact_mod_cast hdeg
  have ho := orthogonal (show (p/legendre).natDegree < 96 by omega)
  have hr := interpolate_exact (p := p%legendre) (by simpa using degree_mod_lt p legendre_ne_zero)
  have hdiv := EuclideanDomain.div_add_mod p legendre
  have he (x : ℝ) : p.eval x = legendre.eval x * (p/legendre).eval x + (p%legendre).eval x := by
    conv_lhs => rw [← hdiv]
    rw [eval_add, eval_mul]
  have hn (i : Fin 96) : p.eval (root i) = (p%legendre).eval (root i) := by
    simpa only [(root_spec i).2, zero_mul, zero_add] using he (root i)
  calc
    _ = ∫ x in (0:ℝ)..1, legendre.eval x * (p/legendre).eval x + (p%legendre).eval x := by simp_rw [← he]
    _ = _ := by
      rw [intervalIntegral.integral_add
        (f := fun x : ℝ => legendre.eval x * (p/legendre).eval x)
        (g := fun x : ℝ => (p%legendre).eval x)
        ((legendre.continuous.mul (p/legendre).continuous).intervalIntegrable ..)
        ((p%legendre).continuous.intervalIntegrable ..), ho, zero_add, hr]
      simp only [hn]

def weight (i : Fin 96) : ℝ := 2*shiftedWeight i

theorem exact_degree_191 {p : ℝ[X]} (hp : p.natDegree ≤ 191) :
    ∫ x in (-1:ℝ)..1, p.eval x = ∑ i, weight i * p.eval (node i) := by
  let a : ℝ[X] := C 2 * X - C 1
  have ha : a.natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  have hq : (p.comp a).natDegree ≤ 191 :=
    natDegree_comp_le.trans <| (Nat.mul_le_mul_left _ ha).trans (by simpa using hp)
  have h := shifted_exact hq
  have changeVar := intervalIntegral.smul_integral_comp_mul_sub (a := 0) (b := 1)
    (fun x : ℝ => p.eval x) 2 1
  norm_num [smul_eq_mul] at changeVar
  simp only [a, eval_comp, eval_sub, eval_mul, eval_C, eval_X] at h
  rw [← changeVar, h, mul_sum]
  simp [weight, node, mul_assoc]

end SphericalLogEnergy.Gauss

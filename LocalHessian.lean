/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic

noncomputable section

namespace SphericalLogEnergy.Sector
open Set

structure Symmetric3 (α : Type*) where
  xx : α
  yy : α
  zz : α
  xy : α
  xz : α
  yz : α

def Symmetric3.eval {α : Type*} [CommRing α] (A : Symmetric3 α) (x y z : α) : α :=
  A.xx * x ^ 2 + A.yy * y ^ 2 + A.zz * z ^ 2 +
    2 * A.xy * x * y + 2 * A.xz * x * z + 2 * A.yz * y * z

theorem weighted_cross_nonneg (h x y s : ℝ) (hs : 0 < s) :
    0 ≤ |h| * (x ^ 2 / s + s * y ^ 2) + 2 * h * x * y := by
  apply nonneg_of_mul_nonneg_right (a := s) _ hs
  by_cases hh : 0 ≤ h
  · have heq : s * (|h| * (x ^ 2 / s + s * y ^ 2) + 2 * h * x * y) =
        h * (x + s * y) ^ 2 := by
      rw [abs_of_nonneg hh]
      field_simp [ne_of_gt hs]
      <;> ring
    rw [heq]
    exact mul_nonneg hh (sq_nonneg _)
  · have hh' : h ≤ 0 := le_of_lt (lt_of_not_ge hh)
    have heq : s * (|h| * (x ^ 2 / s + s * y ^ 2) + 2 * h * x * y) =
        (-h) * (x - s * y) ^ 2 := by
      rw [abs_of_nonpos hh']
      field_simp [ne_of_gt hs]
      <;> ring
    rw [heq]
    exact mul_nonneg (neg_nonneg.mpr hh') (sq_nonneg _)

theorem Symmetric3.weightedDiagonalLower (A : Symmetric3 ℝ) (x y z s : ℝ) (hs : 0 < s) :
    (A.xx - |A.xy| / s - |A.xz| / s) * x ^ 2 +
      (A.yy - s * |A.xy| - |A.yz|) * y ^ 2 +
      (A.zz - s * |A.xz| - |A.yz|) * z ^ 2 ≤ A.eval x y z := by
  have hxy := weighted_cross_nonneg A.xy x y s hs
  have hxz := weighted_cross_nonneg A.xz x z s hs
  have hyz := weighted_cross_nonneg A.yz y z 1 (by norm_num)
  simp only [div_one, one_mul] at hyz
  dsimp [Symmetric3.eval]
  simp only [div_eq_mul_inv] at hxy hxz ⊢
  nlinarith

/-- A second-derivative lower bound controls the actual function on an
entire segment, including its endpoints. -/
theorem quadraticLower_of_secondDerivative (f : ℝ → ℝ) (a b lower : ℝ)
    (hsmooth : ∀ x ∈ uIcc a b, ContDiffAt ℝ 2 f x)
    (hsecond : ∀ x ∈ uIoo a b, lower ≤ deriv (deriv f) x) :
    f a + deriv f a * (b - a) + lower * (b - a) ^ 2 / 2 ≤ f b := by
  by_cases hab : a = b
  · subst b
    simp
  have hf : ContDiffOn ℝ 2 f (uIcc a b) :=
    fun x hx => (hsmooth x hx).contDiffWithinAt
  obtain ⟨c, hc, heq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hab hf
  have hu : UniqueDiffOn ℝ (uIcc a b) := uniqueDiffOn_Icc (by grind)
  have hda : DifferentiableAt ℝ f a := (hsmooth a left_mem_uIcc).differentiableAt (by norm_num)
  have hwithin := hda.derivWithin (hu a left_mem_uIcc)
  norm_num [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_one,
    hwithin, iteratedDeriv_succ, iteratedDeriv_zero] at heq
  have hmul := mul_nonneg (sub_nonneg.mpr (hsecond c hc)) (sq_nonneg (b - a))
  nlinarith


/-- Allow 0.0000005 in each entry for the analytic truncation error after
rounding the finite Hessian table outwards. -/
structure ReferenceHessianBounds (H : Symmetric3 ℝ) : Prop where
  xx : 1.1476 ≤ H.xx
  yy : 0.01012 ≤ H.yy
  zz : 0.01097 ≤ H.zz
  xy : |H.xy| ≤ 0.00281
  xz : |H.xz| ≤ 0.060
  yz : |H.yz| ≤ 0.00129

theorem reference_curvature {H : Symmetric3 ℝ} (h : ReferenceHessianBounds H) (x y z : ℝ) :
    0.0036 * (x^2+y^2+z^2) ≤ H.eval x y z := by
  apply le_trans _ (H.weightedDiagonalLower x y z (1/10) (by norm_num))
  have hx : 0.0036 ≤ H.xx - |H.xy| / (1/10) - |H.xz| / (1/10) := by
    linarith only [h.xx, h.xy, h.xz]
  have hy : 0.0036 ≤ H.yy - (1/10)*|H.xy| - |H.yz| := by
    linarith only [h.yy, h.xy, h.yz]
  have hz : 0.0036 ≤ H.zz - (1/10)*|H.xz| - |H.yz| := by
    linarith only [h.zz, h.xz, h.yz]
  linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg x),
    mul_le_mul_of_nonneg_right hy (sq_nonneg y), mul_le_mul_of_nonneg_right hz (sq_nonneg z)]

theorem reference_segment_lower {f : ℝ → ℝ} {x y z : ℝ}
    (hsmooth : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 2 f t)
    (h₀ : f 0 = 0) (hs : deriv f 0 = 0)
    (hH : ∀ t ∈ Ioo (0:ℝ) 1, ∃ H, ReferenceHessianBounds H ∧ deriv (deriv f) t = H.eval x y z) :
    0.0018 * (x^2+y^2+z^2) ≤ f 1 := by
  have h := quadraticLower_of_secondDerivative f 0 1 (0.0036*(x^2+y^2+z^2))
    (by simpa using hsmooth) (by
      intro t ht
      obtain ⟨H,h,e⟩ := hH t (by simpa using ht)
      rw [e]
      exact reference_curvature h ..)
  rw [h₀, hs] at h
  linarith

end SphericalLogEnergy.Sector

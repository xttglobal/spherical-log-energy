/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale7.HessianTaylor

/-! Executable rational checks for the quadratic matrix witnesses. Numerical
derivative enclosures are supplied by the verified arithmetic evaluator. -/

namespace Smale7

open LeanCert.Core LeanCert.Engine

def intervalDeviation (I : IntervalDyadic) (q : ℚ) : ℚ :=
  max |I.lo.toRat - q| |I.hi.toRat - q|

theorem intervalDeviation_sound (I : IntervalDyadic) (q : ℚ) (x : ℝ)
    (hx : x ∈ I) : |x - (q : ℝ)| ≤ (intervalDeviation I q : ℝ) := by
  have hlo : |(I.lo.toRat : ℝ) - (q : ℝ)| ≤ (intervalDeviation I q : ℝ) := by
    exact_mod_cast (le_max_left |I.lo.toRat - q| |I.hi.toRat - q|)
  have hhi : |(I.hi.toRat : ℝ) - (q : ℝ)| ≤ (intervalDeviation I q : ℝ) := by
    exact_mod_cast (le_max_right |I.lo.toRat - q| |I.hi.toRat - q|)
  rw [abs_le] at hlo hhi ⊢
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

def Symmetric3.real (A : Symmetric3 ℚ) : Symmetric3 ℝ :=
  ⟨A.xx, A.yy, A.zz, A.xy, A.xz, A.yz⟩

def Symmetric3.Enclosed (H : Symmetric3 ℝ) (I : Symmetric3 IntervalDyadic) : Prop :=
  H.xx ∈ I.xx ∧ H.yy ∈ I.yy ∧ H.zz ∈ I.zz ∧
  H.xy ∈ I.xy ∧ H.xz ∈ I.xz ∧ H.yz ∈ I.yz

def checkLowerMatrix (I : Symmetric3 IntervalDyadic) (A : Symmetric3 ℚ) (s : ℚ) : Bool :=
  decide (0 < s ∧
    A.xx ≤ I.xx.lo.toRat - intervalDeviation I.xy A.xy / s - intervalDeviation I.xz A.xz / s ∧
    A.yy ≤ I.yy.lo.toRat - s * intervalDeviation I.xy A.xy - intervalDeviation I.yz A.yz ∧
    A.zz ≤ I.zz.lo.toRat - s * intervalDeviation I.xz A.xz - intervalDeviation I.yz A.yz)

theorem checkLowerMatrix_sound (I : Symmetric3 IntervalDyadic) (A : Symmetric3 ℚ) (s : ℚ)
    (hcheck : checkLowerMatrix I A s = true) (H : Symmetric3 ℝ) (hH : H.Enclosed I)
    (x y z : ℝ) : A.real.eval x y z ≤ H.eval x y z := by
  simp only [checkLowerMatrix, decide_eq_true_eq] at hcheck
  rcases hH with ⟨hxx, hyy, hzz, hxy, hxz, hyz⟩
  let B : Symmetric3 ℝ :=
    ⟨I.xx.lo.toRat, I.yy.lo.toRat, I.zz.lo.toRat, A.xy, A.xz, A.yz⟩
  let R : Symmetric3 ℝ :=
    ⟨0, 0, 0, intervalDeviation I.xy A.xy, intervalDeviation I.xz A.xz,
      intervalDeviation I.yz A.yz⟩
  have hs : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hcheck.1
  have hbound := Symmetric3.corrected_lower H B R x y z s hs
    (by simpa [B, R] using hxx.1) (by simpa [B, R] using hyy.1)
    (by simpa [B, R] using hzz.1)
    (intervalDeviation_sound I.xy A.xy H.xy hxy)
    (intervalDeviation_sound I.xz A.xz H.xz hxz)
    (intervalDeviation_sound I.yz A.yz H.yz hyz)
  have hdxx : A.real.xx ≤ (B.corrected R s).xx := by
    dsimp [Symmetric3.real, Symmetric3.corrected, B, R]
    push_cast
    simpa using (show (A.xx : ℝ) ≤
      ((I.xx.lo.toRat - intervalDeviation I.xy A.xy / s - intervalDeviation I.xz A.xz / s : ℚ) : ℝ)
      by exact_mod_cast hcheck.2.1)
  have hdyy : A.real.yy ≤ (B.corrected R s).yy := by
    dsimp [Symmetric3.real, Symmetric3.corrected, B, R]
    push_cast
    simpa using (show (A.yy : ℝ) ≤
      ((I.yy.lo.toRat - s * intervalDeviation I.xy A.xy - intervalDeviation I.yz A.yz : ℚ) : ℝ)
      by exact_mod_cast hcheck.2.2.1)
  have hdzz : A.real.zz ≤ (B.corrected R s).zz := by
    dsimp [Symmetric3.real, Symmetric3.corrected, B, R]
    push_cast
    simpa using (show (A.zz : ℝ) ≤
      ((I.zz.lo.toRat - s * intervalDeviation I.xz A.xz - intervalDeviation I.yz A.yz : ℚ) : ℝ)
      by exact_mod_cast hcheck.2.2.2)
  have hx := mul_le_mul_of_nonneg_right hdxx (sq_nonneg x)
  have hy := mul_le_mul_of_nonneg_right hdyy (sq_nonneg y)
  have hz := mul_le_mul_of_nonneg_right hdzz (sq_nonneg z)
  dsimp [Symmetric3.eval, Symmetric3.real, Symmetric3.corrected, B, R] at *
  linarith

structure LDLWitness where
  p : ℚ
  q : ℚ
  r : ℚ
  u : ℚ
  v : ℚ
  w : ℚ

def checkLDL (A : Symmetric3 ℚ) (L : LDLWitness) : Bool :=
  decide (0 ≤ L.p ∧ 0 ≤ L.q ∧ 0 ≤ L.r ∧
    A.xx = L.p ∧ A.xy = L.p * L.u ∧ A.xz = L.p * L.v ∧
    A.yy = L.q + L.p * L.u ^ 2 ∧ A.yz = L.q * L.w + L.p * L.u * L.v ∧
    A.zz = L.r + L.q * L.w ^ 2 + L.p * L.v ^ 2)

theorem checkLDL_sound (A : Symmetric3 ℚ) (L : LDLWitness)
    (hcheck : checkLDL A L = true) (x y z : ℝ) : 0 ≤ A.real.eval x y z := by
  simp only [checkLDL, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨hp, hq, hr, hxx, hxy, hxz, hyy, hyz, hzz⟩
  apply A.real.nonneg_of_ldl L.p L.q L.r L.u L.v L.w
    (by exact_mod_cast hp) (by exact_mod_cast hq) (by exact_mod_cast hr)
  all_goals dsimp [Symmetric3.real]
  · exact_mod_cast hxx
  · exact_mod_cast hxy
  · exact_mod_cast hxz
  · exact_mod_cast hyy
  · exact_mod_cast hyz
  · exact_mod_cast hzz

def supportingLower (centre : ℚ) (gradient : Fin 3 → IntervalDyadic)
    (radius probe : Fin 3 → ℚ) (A : Symmetric3 ℚ) : ℚ :=
  centre - A.eval (probe 0) (probe 1) (probe 2) / 2 -
    radius 0 * intervalDeviation (gradient 0) (-(A.xx * probe 0 + A.xy * probe 1 + A.xz * probe 2)) -
    radius 1 * intervalDeviation (gradient 1) (-(A.xy * probe 0 + A.yy * probe 1 + A.yz * probe 2)) -
    radius 2 * intervalDeviation (gradient 2) (-(A.xz * probe 0 + A.yz * probe 1 + A.zz * probe 2))

theorem supportingLower_sound (centre : ℚ) (gradient : Fin 3 → IntervalDyadic)
    (radius probe : Fin 3 → ℚ) (A : Symmetric3 ℚ) (c : ℝ) (g : Parameters3)
    (hc : (centre : ℝ) ≤ c) (hg : ∀ i, g i ∈ gradient i) (hr : ∀ i, 0 ≤ radius i) :
    (supportingLower centre gradient radius probe A : ℝ) ≤
      c - A.real.eval (probe 0) (probe 1) (probe 2) / 2 -
        (radius 0 : ℝ) * |g 0 + A.real.xx * probe 0 + A.real.xy * probe 1 + A.real.xz * probe 2| -
        (radius 1 : ℝ) * |g 1 + A.real.xy * probe 0 + A.real.yy * probe 1 + A.real.yz * probe 2| -
        (radius 2 : ℝ) * |g 2 + A.real.xz * probe 0 + A.real.yz * probe 1 + A.real.zz * probe 2| := by
  have hx := intervalDeviation_sound (gradient 0)
    (-(A.xx * probe 0 + A.xy * probe 1 + A.xz * probe 2)) (g 0) (hg 0)
  have hy := intervalDeviation_sound (gradient 1)
    (-(A.xy * probe 0 + A.yy * probe 1 + A.yz * probe 2)) (g 1) (hg 1)
  have hz := intervalDeviation_sound (gradient 2)
    (-(A.xz * probe 0 + A.yz * probe 1 + A.zz * probe 2)) (g 2) (hg 2)
  have hr' (i : Fin 3) : (0 : ℝ) ≤ (radius i : ℝ) := by exact_mod_cast hr i
  have hx' := mul_le_mul_of_nonneg_left hx (hr' 0)
  have hy' := mul_le_mul_of_nonneg_left hy (hr' 1)
  have hz' := mul_le_mul_of_nonneg_left hz (hr' 2)
  dsimp [supportingLower, Symmetric3.real, Symmetric3.eval]
  push_cast at *
  simp only [sub_neg_eq_add, ← add_assoc] at hx' hy' hz'
  linarith

theorem checked_program_box_supportingLower (p : ExpressionProgram) (next index : Nat)
    (v : Nat → ℝ) (radius probe : Fin 3 → ℚ) (A : Symmetric3 ℚ) (L : LDLWitness)
    (I : Symmetric3 IntervalDyadic) (s centre : ℚ) (gradient : Fin 3 → IntervalDyadic)
    (hdom : ∀ x, InBox3 (fun i => (radius i : ℝ)) x → programDomain p next (parameterEnv v x))
    (hH : ∀ x, InBox3 (fun i => (radius i : ℝ)) x → (programHessian3 p next index v x).Enclosed I)
    (hmatrix : checkLowerMatrix I A s = true) (hLDL : checkLDL A L = true)
    (hc : (centre : ℝ) ≤ runExpressions p next v index)
    (hg : ∀ i, programGradient3 p next index v i ∈ gradient i)
    (hr : ∀ i, 0 ≤ radius i) (d : Parameters3)
    (hd : InBox3 (fun i => (radius i : ℝ)) d) :
    (supportingLower centre gradient radius probe A : ℝ) ≤
      runExpressions p next (parameterEnv v d) index := by
  exact le_trans (supportingLower_sound centre gradient radius probe A _ _ hc hg hr)
    (program_box_supportingLower p next index v (fun i => (radius i : ℝ))
      (fun i => (probe i : ℝ)) d A.real hdom
      (fun x hx a b c => checkLowerMatrix_sound I A s hmatrix _ (hH x hx) a b c)
      (checkLDL_sound A L hLDL) hd)

def scalarQuadraticLower (lambda gradient radius : ℚ) : ℚ :=
  if 0 < lambda ∧ gradient ≤ lambda * radius then -gradient ^ 2 / (2 * lambda)
  else -gradient * radius + lambda * radius ^ 2 / 2

theorem scalarQuadraticLower_interior (lambda gradient g x : ℝ)
    (hl : 0 < lambda) (hg : |g| ≤ gradient) :
    -gradient ^ 2 / (2 * lambda) ≤ g * x + lambda * x ^ 2 / 2 := by
  have hG : 0 ≤ gradient := le_trans (abs_nonneg _) hg
  have hg' := abs_le.mp hg
  have hgsq : g ^ 2 ≤ gradient ^ 2 := by nlinarith
  apply (mul_le_mul_iff_of_pos_left (show 0 < 2 * lambda by positivity)).mp
  field_simp [ne_of_gt hl]
  nlinarith [sq_nonneg (lambda * x + g)]

theorem scalarQuadraticLower_boundary (lambda gradient radius g x : ℝ)
    (hg : |g| ≤ gradient) (hx : |x| ≤ radius)
    (hcase : lambda ≤ 0 ∨ lambda * radius ≤ gradient) :
    -gradient * radius + lambda * radius ^ 2 / 2 ≤ g * x + lambda * x ^ 2 / 2 := by
  have hG : 0 ≤ gradient := le_trans (abs_nonneg _) hg
  have hr : 0 ≤ radius := le_trans (abs_nonneg _) hx
  have hlin := linear_box_lower g x |x| le_rfl
  have hmul := mul_le_mul_of_nonneg_left hg (abs_nonneg x)
  have hc : 0 ≤ gradient - lambda * (radius + |x|) / 2 := by
    by_cases hl : lambda ≤ 0
    · have hprod := mul_nonpos_of_nonpos_of_nonneg hl (add_nonneg hr (abs_nonneg x))
      linarith
    · have hl' : 0 ≤ lambda := le_of_lt (lt_of_not_ge hl)
      have hbound := hcase.resolve_left hl
      have hprod := mul_le_mul_of_nonneg_left hx hl'
      linarith
  have hfactor := mul_nonneg (sub_nonneg.mpr hx) hc
  have hsq : lambda * |x| ^ 2 = lambda * x ^ 2 := by rw [sq_abs]
  nlinarith

theorem scalarQuadraticLower_sound (lambda gradient radius : ℚ) (g x : ℝ)
    (hg : |g| ≤ (gradient : ℝ)) (hx : |x| ≤ (radius : ℝ)) :
    (scalarQuadraticLower lambda gradient radius : ℝ) ≤
      g * x + (lambda : ℝ) * x ^ 2 / 2 := by
  unfold scalarQuadraticLower
  split
  · rename_i h
    push_cast
    exact scalarQuadraticLower_interior lambda gradient g x (by exact_mod_cast h.1) hg
  · rename_i h
    push_cast
    apply scalarQuadraticLower_boundary lambda gradient radius g x hg hx
    by_cases hl : lambda ≤ 0
    · left; exact_mod_cast hl
    · right
      have h' : lambda * radius < gradient := by push_neg at h; exact h (lt_of_not_ge hl)
      exact_mod_cast le_of_lt h'

def diagonalMatrix (lambda : Fin 3 → ℚ) : Symmetric3 ℚ :=
  ⟨lambda 0, lambda 1, lambda 2, 0, 0, 0⟩

def diagonalLower (centre : ℚ) (gradient : Fin 3 → IntervalDyadic)
    (radius lambda : Fin 3 → ℚ) : ℚ :=
  centre + scalarQuadraticLower (lambda 0) (intervalDeviation (gradient 0) 0) (radius 0) +
    scalarQuadraticLower (lambda 1) (intervalDeviation (gradient 1) 0) (radius 1) +
    scalarQuadraticLower (lambda 2) (intervalDeviation (gradient 2) 0) (radius 2)

theorem checked_program_box_diagonalLower (p : ExpressionProgram) (next index : Nat)
    (v : Nat → ℝ) (radius lambda : Fin 3 → ℚ) (I : Symmetric3 IntervalDyadic)
    (s centre : ℚ) (gradient : Fin 3 → IntervalDyadic)
    (hdom : ∀ x, InBox3 (fun i => (radius i : ℝ)) x → programDomain p next (parameterEnv v x))
    (hH : ∀ x, InBox3 (fun i => (radius i : ℝ)) x → (programHessian3 p next index v x).Enclosed I)
    (hmatrix : checkLowerMatrix I (diagonalMatrix lambda) s = true)
    (hc : (centre : ℝ) ≤ runExpressions p next v index)
    (hg : ∀ i, programGradient3 p next index v i ∈ gradient i)
    (d : Parameters3) (hd : InBox3 (fun i => (radius i : ℝ)) d) :
    (diagonalLower centre gradient radius lambda : ℝ) ≤
      runExpressions p next (parameterEnv v d) index := by
  have hgrad (i : Fin 3) : |programGradient3 p next index v i| ≤
      (intervalDeviation (gradient i) 0 : ℝ) := by
    simpa using intervalDeviation_sound (gradient i) 0 _ (hg i)
  have hb (i : Fin 3) := scalarQuadraticLower_sound (lambda i)
    (intervalDeviation (gradient i) 0) (radius i)
    (programGradient3 p next index v i) (d i) (hgrad i) (hd i)
  have hquad := program_box_quadraticLower p next index v (fun i => (radius i : ℝ)) d
    (diagonalMatrix lambda).real hdom
    (fun x hx a b c => checkLowerMatrix_sound I (diagonalMatrix lambda) s hmatrix _ (hH x hx) a b c) hd
  dsimp [diagonalLower]
  push_cast
  dsimp [diagonalMatrix, Symmetric3.real, Symmetric3.eval] at hquad
  linarith [hb 0, hb 1, hb 2]

#print axioms checkLowerMatrix_sound
#print axioms checkLDL_sound
#print axioms supportingLower_sound
#print axioms checked_program_box_supportingLower
#print axioms scalarQuadraticLower_sound
#print axioms checked_program_box_diagonalLower

end Smale7

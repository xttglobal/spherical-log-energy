/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale7.QuadraticCertificate
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Assemble checked coordinate derivatives into the Hessian used to bound
the actual finite program on a three-parameter box. -/

namespace Smale7

open Set
open scoped Topology

abbrev Parameters3 := Fin 3 → ℝ

def embed3 (x : Parameters3) (i : Nat) : ℝ :=
  if h : i < 3 then x ⟨i, h⟩ else 0

def parameterEnv (v : Nat → ℝ) (x : Parameters3) (i : Nat) : ℝ :=
  v i + embed3 x i

def basis3 (i : Fin 3) : Parameters3 := Pi.single i 1

@[simp] theorem parameterEnv_zero (v : Nat → ℝ) : parameterEnv v 0 = v := by
  funext i
  simp [parameterEnv, embed3]

theorem parameterEnv_affine (v : Nat → ℝ) (x d : Parameters3) (t : ℝ) :
    parameterEnv v (x + t • d) = affineEnv (parameterEnv v x) (embed3 d) t := by
  funext i
  by_cases hi : i < 3 <;> simp [parameterEnv, embed3, affineEnv, hi] <;> ring

theorem parameterEnv_contDiffAt (v : Nat → ℝ) (x : Parameters3)
    (order : WithTop ℕ∞) (i : Nat) :
    ContDiffAt ℝ order (fun y => parameterEnv v y i) x := by
  by_cases hi : i < 3
  · simp only [parameterEnv, embed3, dif_pos hi]
    fun_prop
  · simp only [parameterEnv, embed3, dif_neg hi]
    exact contDiffAt_const

theorem deriv_affine_eq_fderiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x d : E) (hf : DifferentiableAt ℝ f x) :
    deriv (fun t : ℝ => f (x + t • d)) 0 = fderiv ℝ f x d := by
  have hline : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
    simpa only [Pi.add_apply, zero_add, one_smul] using
      (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id' 0).smul_const d)
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • d) := by
    simpa using hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt 0 hline).deriv

theorem program_first_eq_fderiv (p : ExpressionProgram) (next index : Nat)
    (v : Nat → ℝ) (x d : Parameters3) (hdom : programDomain p next (parameterEnv v x)) :
    directionalDerivative (embed3 d) (fun w => runExpressions p next w index)
        (parameterEnv v x) =
      fderiv ℝ (fun y => runExpressions p next (parameterEnv v y) index) x d := by
  have hf := runExpressions_contDiffAt p next 1 (parameterEnv v) x
    (parameterEnv_contDiffAt v x 1) hdom index
  simp only [directionalDerivative, ← parameterEnv_affine]
  exact deriv_affine_eq_fderiv _ x d (hf.differentiableAt (by norm_num))

theorem program_second_eq_fderiv (p : ExpressionProgram) (next index : Nat)
    (v : Nat → ℝ) (x d e : Parameters3) (hdom : programDomain p next (parameterEnv v x)) :
    higherDerivative [embed3 d, embed3 e] (fun w => runExpressions p next w index)
        (parameterEnv v x) =
      fderiv ℝ (fderiv ℝ (fun y => runExpressions p next (parameterEnv v y) index)) x e d := by
  let f : Parameters3 → ℝ := fun y => runExpressions p next (parameterEnv v y) index
  have hf : ContDiffAt ℝ 2 f x := runExpressions_contDiffAt p next 2 (parameterEnv v) x
    (parameterEnv_contDiffAt v x 2) hdom index
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hnear := programDomain_eventually p next (parameterEnv v) x
    (fun i => (parameterEnv_contDiffAt v x 0 i).continuousAt) hdom
  have heq : (fun y => directionalDerivative (embed3 d)
      (fun w => runExpressions p next w index) (parameterEnv v y)) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ f y d) := by
    filter_upwards [hnear] with y hy
    exact program_first_eq_fderiv p next index v y d hy
  have hline : ContinuousAt (fun t : ℝ => x + t • e) 0 := by fun_prop
  have heqline := heq.comp_tendsto (by simpa using hline.tendsto)
  simp only [Function.comp_def] at heqline
  change deriv (fun t => directionalDerivative (embed3 d)
    (fun w => runExpressions p next w index)
    (affineEnv (parameterEnv v x) (embed3 e) t)) 0 = _
  simp only [← parameterEnv_affine]
  rw [heqline.deriv_eq]
  rw [deriv_affine_eq_fderiv _ x e (hdf.clm_apply (differentiableAt_const d))]
  rw [fderiv_clm_apply hdf (differentiableAt_const d)]
  simp [f]

noncomputable def programHessian3 (p : ExpressionProgram) (next index : Nat)
    (v : Nat → ℝ) (x : Parameters3) : Symmetric3 ℝ :=
  let h (i j : Fin 3) := higherDerivative [embed3 (basis3 i), embed3 (basis3 j)]
    (fun w => runExpressions p next w index) (parameterEnv v x)
  ⟨h 0 0, h 1 1, h 2 2, h 0 1, h 0 2, h 1 2⟩

theorem parameters3_decompose (d : Parameters3) :
    d = d 0 • basis3 0 + d 1 • basis3 1 + d 2 • basis3 2 := by
  ext i
  fin_cases i <;> simp [basis3, Pi.single_apply]

theorem program_second_eq_hessian (p : ExpressionProgram) (next index : Nat)
    (v : Nat → ℝ) (x d : Parameters3) (hdom : programDomain p next (parameterEnv v x)) :
    higherDerivative [embed3 d, embed3 d] (fun w => runExpressions p next w index)
        (parameterEnv v x) = (programHessian3 p next index v x).eval (d 0) (d 1) (d 2) := by
  let f : Parameters3 → ℝ := fun y => runExpressions p next (parameterEnv v y) index
  have hf : ContDiffAt ℝ 2 f x := runExpressions_contDiffAt p next 2 (parameterEnv v) x
    (parameterEnv_contDiffAt v x 2) hdom index
  have hs := hf.isSymmSndFDerivAt (by norm_num [minSmoothness])
  simp only [programHessian3, Symmetric3.eval, program_second_eq_fderiv p next index v x _ _ hdom]
  let H := fderiv ℝ (fderiv ℝ f) x
  change H d d = _
  conv_lhs => rw [parameters3_decompose d]
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  have h01 : H (basis3 0) (basis3 1) = H (basis3 1) (basis3 0) := hs _ _
  have h02 : H (basis3 0) (basis3 2) = H (basis3 2) (basis3 0) := hs _ _
  have h12 : H (basis3 1) (basis3 2) = H (basis3 2) (basis3 1) := hs _ _
  change _ = H (basis3 0) (basis3 0) * (d 0) ^ 2 +
    H (basis3 1) (basis3 1) * (d 1) ^ 2 + H (basis3 2) (basis3 2) * (d 2) ^ 2 +
    2 * H (basis3 1) (basis3 0) * d 0 * d 1 +
    2 * H (basis3 2) (basis3 0) * d 0 * d 2 +
    2 * H (basis3 2) (basis3 1) * d 1 * d 2
  rw [h01, h02, h12]
  ring

noncomputable def programGradient3 (p : ExpressionProgram) (next index : Nat)
    (v : Nat → ℝ) : Parameters3 := fun i =>
  directionalDerivative (embed3 (basis3 i)) (fun w => runExpressions p next w index) v

theorem program_first_eq_gradient (p : ExpressionProgram) (next index : Nat)
    (v : Nat → ℝ) (d : Parameters3) (hdom : programDomain p next v) :
    directionalDerivative (embed3 d) (fun w => runExpressions p next w index) v =
      programGradient3 p next index v 0 * d 0 +
      programGradient3 p next index v 1 * d 1 +
      programGradient3 p next index v 2 * d 2 := by
  have hd (e : Parameters3) := program_first_eq_fderiv p next index v 0 e
    (by simpa using hdom)
  simp only [parameterEnv_zero] at hd
  simp only [programGradient3, hd]
  let D := fderiv ℝ (fun y => runExpressions p next (parameterEnv v y) index) 0
  change D d = D (basis3 0) * d 0 + D (basis3 1) * d 1 + D (basis3 2) * d 2
  conv_lhs => rw [parameters3_decompose d]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

def InBox3 (radius x : Parameters3) : Prop := ∀ i, |x i| ≤ radius i

theorem InBox3.radius_nonneg {radius x : Parameters3} (hx : InBox3 radius x) (i : Fin 3) :
    0 ≤ radius i := le_trans (abs_nonneg _) (hx i)

theorem InBox3.zero {radius x : Parameters3} (hx : InBox3 radius x) : InBox3 radius 0 := by
  intro i
  simpa using hx.radius_nonneg i

theorem InBox3.segment {radius x : Parameters3} (hx : InBox3 radius x)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : InBox3 radius (t • x) := by
  intro i
  change |t * x i| ≤ radius i
  rw [abs_mul, abs_of_nonneg ht.1]
  exact le_trans (mul_le_of_le_one_left (abs_nonneg _) ht.2) (hx i)

theorem affineEnv_embed3 (v : Nat → ℝ) (d : Parameters3) (t : ℝ) :
    affineEnv v (embed3 d) t = parameterEnv v (t • d) := by
  simpa using (parameterEnv_affine v 0 d t).symm

/-- A uniform lower matrix for the six actual Hessian entries gives a
quadratic lower bound for the actual program throughout the box. -/
theorem program_box_quadraticLower (p : ExpressionProgram) (next index : Nat)
    (v : Nat → ℝ) (radius d : Parameters3) (A : Symmetric3 ℝ)
    (hdom : ∀ x, InBox3 radius x → programDomain p next (parameterEnv v x))
    (hH : ∀ x, InBox3 radius x → ∀ a b c,
      A.eval a b c ≤ (programHessian3 p next index v x).eval a b c)
    (hd : InBox3 radius d) :
    runExpressions p next v index +
        programGradient3 p next index v 0 * d 0 +
        programGradient3 p next index v 1 * d 1 +
        programGradient3 p next index v 2 * d 2 + A.eval (d 0) (d 1) (d 2) / 2 ≤
      runExpressions p next (parameterEnv v d) index := by
  have hsource : programDomain p next v := by simpa using hdom 0 hd.zero
  have hsegment (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      programDomain p next (affineEnv v (embed3 d) t) := by
    rw [affineEnv_embed3]
    exact hdom _ (hd.segment t ht)
  have hsecond (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      A.eval (d 0) (d 1) (d 2) ≤
        higherDerivative [embed3 d, embed3 d] (fun w => runExpressions p next w index)
          (affineEnv v (embed3 d) t) := by
    have hbox := hd.segment t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    rw [affineEnv_embed3, program_second_eq_hessian p next index v _ d (hdom _ hbox)]
    exact hH _ hbox _ _ _
  have ht := program_quadraticLower p next v (embed3 d) index (A.eval (d 0) (d 1) (d 2))
    hsegment hsecond
  rw [program_first_eq_gradient p next index v d hsource, affineEnv_embed3] at ht
  simpa only [one_smul, ← add_assoc] using ht

/-- Exact supporting-plane witnesses certify the finite function on a whole
box once the matrix lower bound has been checked. -/
theorem program_box_supportingLower (p : ExpressionProgram) (next index : Nat)
    (v : Nat → ℝ) (radius probe d : Parameters3) (A : Symmetric3 ℝ)
    (hdom : ∀ x, InBox3 radius x → programDomain p next (parameterEnv v x))
    (hH : ∀ x, InBox3 radius x → ∀ a b c,
      A.eval a b c ≤ (programHessian3 p next index v x).eval a b c)
    (hA : ∀ a b c, 0 ≤ A.eval a b c) (hd : InBox3 radius d) :
    runExpressions p next v index - A.eval (probe 0) (probe 1) (probe 2) / 2 -
        radius 0 * |programGradient3 p next index v 0 +
          A.xx * probe 0 + A.xy * probe 1 + A.xz * probe 2| -
        radius 1 * |programGradient3 p next index v 1 +
          A.xy * probe 0 + A.yy * probe 1 + A.yz * probe 2| -
        radius 2 * |programGradient3 p next index v 2 +
          A.xz * probe 0 + A.yz * probe 1 + A.zz * probe 2| ≤
      runExpressions p next (parameterEnv v d) index := by
  exact le_trans (A.supporting_plane_box hA (runExpressions p next v index)
    (programGradient3 p next index v 0) (programGradient3 p next index v 1)
    (programGradient3 p next index v 2) (radius 0) (radius 1) (radius 2)
    (probe 0) (probe 1) (probe 2) (d 0) (d 1) (d 2) (hd 0) (hd 1) (hd 2))
    (program_box_quadraticLower p next index v radius d A hdom hH hd)

#print axioms program_second_eq_fderiv
#print axioms program_second_eq_hessian
#print axioms program_box_quadraticLower
#print axioms program_box_supportingLower

end Smale7

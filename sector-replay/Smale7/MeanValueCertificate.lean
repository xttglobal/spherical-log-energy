/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale7.HessianTaylor
import Mathlib.Analysis.Calculus.MeanValue

/-! One box variation theorem supplies both the M-leaf value bound and the
Hessian variation used by T leaves. Numerical derivative and input membership
checks are separate premises. -/

namespace Smale7

open Set
open scoped Topology

theorem jetInput_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (order : Nat) (ds : List (Nat → ℝ)) (env : E → Nat → ℝ) (x : E)
    (n : WithTop ℕ∞) (hlen : ds.length = order)
    (hin : ∀ i, ContDiffAt ℝ n (fun y => env y i) x) :
    ∀ i, ContDiffAt ℝ n (fun y => jetInput ds (env y) i) x := by
  induction order generalizing ds env with
  | zero =>
      cases ds with
      | nil => simpa only [jetInput] using hin
      | cons d ds => simp at hlen
  | succ order ih =>
      cases ds with
      | nil => simp at hlen
      | cons d ds =>
          have hlen' : (ds.map liftDirection).length = order := by simpa using hlen
          simp only [jetInput]
          apply ih (ds.map liftDirection) (fun y => interleave (env y) d) hlen'
          intro i
          by_cases hi : i % 2 = 0
          · simpa only [interleave, if_pos hi] using hin (i / 2)
          · simp only [interleave, if_neg hi]
            exact contDiffAt_const

theorem higherDerivative_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ds : List (Nat → ℝ)) (p : ExpressionProgram) (next index : Nat)
    (env : E → Nat → ℝ) (x : E) (n : WithTop ℕ∞)
    (hin : ∀ i, ContDiffAt ℝ n (fun y => env y i) x)
    (hwell : wellFormed p next = true) (hdom : programDomain p next (env x)) :
    ContDiffAt ℝ n (fun y => higherDerivative ds
      (fun w => runExpressions p next w index) (env y)) x := by
  have hnear := programDomain_eventually p next env x (fun i => (hin i).continuousAt) hdom
  have heq : (fun y => higherDerivative ds (fun w => runExpressions p next w index) (env y)) =ᶠ[𝓝 x]
      (fun y => runExpressions (repeatedDual ds.length p) (repeatedInputCount ds.length next)
        (jetInput ds (env y)) (repeatedOutputIndex ds.length index)) := by
    filter_upwards [hnear] with y hy
    exact higherDerivative_correct_of_domain ds p next (env y) index hwell hy
  apply ContDiffAt.congr_of_eventuallyEq ?_ heq
  exact runExpressions_contDiffAt (repeatedDual ds.length p) (repeatedInputCount ds.length next)
    n (fun y => jetInput ds (env y)) x (jetInput_contDiffAt ds.length ds env x n rfl hin)
    (repeatedDual_domain ds.length ds p next (env x) rfl hwell hdom) (repeatedOutputIndex ds.length index)

theorem higherDerivative_append (ds es : List (Nat → ℝ)) (f : (Nat → ℝ) → ℝ) :
    higherDerivative (ds ++ es) f = higherDerivative es (higherDerivative ds f) := by
  induction ds generalizing f with
  | nil => rfl
  | cons d ds ih => simpa only [List.cons_append, higherDerivative] using ih (directionalDerivative d f)

theorem directionalDerivative_parameter_eq (f : (Nat → ℝ) → ℝ) (v : Nat → ℝ)
    (x d : Parameters3) (hf : DifferentiableAt ℝ (fun y => f (parameterEnv v y)) x) :
    directionalDerivative (embed3 d) f (parameterEnv v x) =
      fderiv ℝ (fun y => f (parameterEnv v y)) x d := by
  simp only [directionalDerivative, ← parameterEnv_affine]
  exact deriv_affine_eq_fderiv _ x d hf

theorem higherDerivative_direction_linear (ds : List (Nat → ℝ))
    (p : ExpressionProgram) (next index : Nat) (v : Nat → ℝ) (x d : Parameters3)
    (hwell : wellFormed p next = true) (hdom : programDomain p next (parameterEnv v x)) :
    higherDerivative (ds ++ [embed3 d]) (fun w => runExpressions p next w index) (parameterEnv v x) =
      higherDerivative (ds ++ [embed3 (basis3 0)]) (fun w => runExpressions p next w index) (parameterEnv v x) * d 0 +
      higherDerivative (ds ++ [embed3 (basis3 1)]) (fun w => runExpressions p next w index) (parameterEnv v x) * d 1 +
      higherDerivative (ds ++ [embed3 (basis3 2)]) (fun w => runExpressions p next w index) (parameterEnv v x) * d 2 := by
  let f := higherDerivative ds (fun w => runExpressions p next w index)
  have hf : DifferentiableAt ℝ (fun y => f (parameterEnv v y)) x :=
    (higherDerivative_contDiffAt ds p next index (parameterEnv v) x 1
      (parameterEnv_contDiffAt v x 1) hwell hdom).differentiableAt (by norm_num)
  have he (e : Parameters3) := directionalDerivative_parameter_eq
    (higherDerivative ds (fun w => runExpressions p next w index)) v x e hf
  simp only [higherDerivative_append, higherDerivative]
  rw [he d, he (basis3 0), he (basis3 1), he (basis3 2)]
  let D := fderiv ℝ (fun y => f (parameterEnv v y)) x
  change D d = D (basis3 0) * d 0 + D (basis3 1) * d 1 + D (basis3 2) * d 2
  conv_lhs => rw [parameters3_decompose d]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

theorem higherDerivative_parameter_line (ds : List (Nat → ℝ))
    (f : (Nat → ℝ) → ℝ) (v : Nat → ℝ) (d : Parameters3) (t : ℝ) :
    deriv (fun s => higherDerivative ds f (parameterEnv v (s • d))) t =
      higherDerivative (ds ++ [embed3 d]) f (parameterEnv v (t • d)) := by
  rw [higherDerivative_append]
  simp only [higherDerivative, ← affineEnv_embed3, directionalDerivative_affine]

/-- The same checked derivative bounds control variation of the value (ds=[])
or any selected Hessian entry (ds of length two) on the whole box. -/
theorem higherDerivative_box_variation (ds : List (Nat → ℝ))
    (p : ExpressionProgram) (next index : Nat) (v : Nat → ℝ)
    (radius bounds d : Parameters3) (hwell : wellFormed p next = true)
    (hdom : ∀ x, InBox3 radius x → programDomain p next (parameterEnv v x))
    (hbound : ∀ x, InBox3 radius x → ∀ i : Fin 3,
      |higherDerivative (ds ++ [embed3 (basis3 i)])
        (fun w => runExpressions p next w index) (parameterEnv v x)| ≤ bounds i)
    (hd : InBox3 radius d) :
    |higherDerivative ds (fun w => runExpressions p next w index) (parameterEnv v d) -
      higherDerivative ds (fun w => runExpressions p next w index) v| ≤
      bounds 0 * radius 0 + bounds 1 * radius 1 + bounds 2 * radius 2 := by
  let f := higherDerivative ds (fun w => runExpressions p next w index)
  have hdiff (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      DifferentiableAt ℝ (fun s => f (parameterEnv v (s • d))) t := by
    have h := differentiableAt_higherDerivative_affine ds p next v (embed3 d) t index hwell
      (by rw [affineEnv_embed3]; exact hdom _ (hd.segment t ht))
    simpa only [affineEnv_embed3] using h
  have hderiv (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      ‖deriv (fun s => f (parameterEnv v (s • d))) t‖ ≤
        bounds 0 * radius 0 + bounds 1 * radius 1 + bounds 2 * radius 2 := by
    have hbox := hd.segment t ⟨ht.1, le_of_lt ht.2⟩
    let g : Parameters3 := fun i => higherDerivative (ds ++ [embed3 (basis3 i)])
      (fun w => runExpressions p next w index) (parameterEnv v (t • d))
    have hg (i : Fin 3) : |g i| ≤ bounds i := hbound _ hbox i
    have hG (i : Fin 3) : 0 ≤ bounds i := le_trans (abs_nonneg _) (hg i)
    have hprod (i : Fin 3) : |g i * d i| ≤ bounds i * radius i := by
      rw [abs_mul]
      exact mul_le_mul (hg i) (hd i) (abs_nonneg _) (hG i)
    rw [show (fun s => f (parameterEnv v (s • d))) =
      (fun s => higherDerivative ds (fun w => runExpressions p next w index)
        (parameterEnv v (s • d))) from rfl,
      higherDerivative_parameter_line,
      higherDerivative_direction_linear ds p next index v _ d hwell (hdom _ hbox), Real.norm_eq_abs]
    change |g 0 * d 0 + g 1 * d 1 + g 2 * d 2| ≤ _
    calc
      _ ≤ |g 0 * d 0 + g 1 * d 1| + |g 2 * d 2| := abs_add_le _ _
      _ ≤ (|g 0 * d 0| + |g 1 * d 1|) + |g 2 * d 2| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ _ := add_le_add (add_le_add (hprod 0) (hprod 1)) (hprod 2)
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht => (hdiff t ht).hasDerivAt.hasDerivWithinAt) hderiv
  simpa only [one_smul, zero_smul, parameterEnv_zero, Real.norm_eq_abs] using h

theorem program_box_meanLower (p : ExpressionProgram) (next index : Nat) (v : Nat → ℝ)
    (radius bounds d : Parameters3) (hwell : wellFormed p next = true)
    (hdom : ∀ x, InBox3 radius x → programDomain p next (parameterEnv v x))
    (hbound : ∀ x, InBox3 radius x → ∀ i : Fin 3,
      |directionalDerivative (embed3 (basis3 i))
        (fun w => runExpressions p next w index) (parameterEnv v x)| ≤ bounds i)
    (hd : InBox3 radius d) :
    runExpressions p next v index -
        (bounds 0 * radius 0 + bounds 1 * radius 1 + bounds 2 * radius 2) ≤
      runExpressions p next (parameterEnv v d) index := by
  have h := higherDerivative_box_variation [] p next index v radius bounds d hwell hdom hbound hd
  simpa only [higherDerivative, neg_le_sub_iff_le_add, sub_le_iff_le_add, add_comm] using (abs_le.mp h).1

theorem higherDerivative_prefix_second (ds : List (Nat → ℝ))
    (p : ExpressionProgram) (next index : Nat) (v : Nat → ℝ) (x d e : Parameters3)
    (hwell : wellFormed p next = true) (hdom : programDomain p next (parameterEnv v x)) :
    higherDerivative (ds ++ [embed3 d, embed3 e]) (fun w => runExpressions p next w index)
        (parameterEnv v x) =
      fderiv ℝ (fderiv ℝ (fun y => higherDerivative ds
        (fun w => runExpressions p next w index) (parameterEnv v y))) x e d := by
  let f := higherDerivative ds (fun w => runExpressions p next w index)
  let F := fun y => f (parameterEnv v y)
  have hf : ContDiffAt ℝ 2 F x := higherDerivative_contDiffAt ds p next index (parameterEnv v) x 2
    (parameterEnv_contDiffAt v x 2) hwell hdom
  have hdf : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hnear := programDomain_eventually p next (parameterEnv v) x
    (fun i => (parameterEnv_contDiffAt v x 0 i).continuousAt) hdom
  have heq : (fun y => directionalDerivative (embed3 d) f (parameterEnv v y)) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ F y d) := by
    filter_upwards [hnear] with y hy
    apply directionalDerivative_parameter_eq
    exact (higherDerivative_contDiffAt ds p next index (parameterEnv v) y 1
      (parameterEnv_contDiffAt v y 1) hwell hy).differentiableAt (by norm_num)
  have hline : ContinuousAt (fun t : ℝ => x + t • e) 0 := by fun_prop
  have heqline := heq.comp_tendsto (by simpa using hline.tendsto)
  simp only [Function.comp_def] at heqline
  rw [higherDerivative_append]
  change deriv (fun t => directionalDerivative (embed3 d) f
    (affineEnv (parameterEnv v x) (embed3 e) t)) 0 = _
  simp only [← parameterEnv_affine]
  rw [heqline.deriv_eq, deriv_affine_eq_fderiv _ x e (hdf.clm_apply (differentiableAt_const d)),
    fderiv_clm_apply hdf (differentiableAt_const d)]
  simp [F,f]

theorem higherDerivative_swap_last (ds : List (Nat → ℝ))
    (p : ExpressionProgram) (next index : Nat) (v : Nat → ℝ) (x d e : Parameters3)
    (hwell : wellFormed p next = true) (hdom : programDomain p next (parameterEnv v x)) :
    higherDerivative (ds ++ [embed3 d, embed3 e]) (fun w => runExpressions p next w index) (parameterEnv v x) =
      higherDerivative (ds ++ [embed3 e, embed3 d]) (fun w => runExpressions p next w index) (parameterEnv v x) := by
  rw [higherDerivative_prefix_second ds p next index v x d e hwell hdom,
    higherDerivative_prefix_second ds p next index v x e d hwell hdom]
  exact (higherDerivative_contDiffAt ds p next index (parameterEnv v) x 2
    (parameterEnv_contDiffAt v x 2) hwell hdom).isSymmSndFDerivAt
    (by norm_num [minSmoothness]) e d

theorem higherDerivative_parameter_affine (ds : List (Nat → ℝ)) (f : (Nat → ℝ) → ℝ)
    (v : Nat → ℝ) (x d : Parameters3) (t : ℝ) :
    deriv (fun s => higherDerivative ds f (parameterEnv v (x + s • d))) t =
      higherDerivative (ds ++ [embed3 d]) f (parameterEnv v (x + t • d)) := by
  rw [higherDerivative_append]
  simp only [higherDerivative, parameterEnv_affine, directionalDerivative_affine]

theorem higherDerivative_swap_first_of_three (p : ExpressionProgram) (next index : Nat)
    (v : Nat → ℝ) (x a b c : Parameters3) (hwell : wellFormed p next = true)
    (hdom : programDomain p next (parameterEnv v x)) :
    higherDerivative [embed3 a, embed3 b, embed3 c] (fun w => runExpressions p next w index) (parameterEnv v x) =
      higherDerivative [embed3 b, embed3 a, embed3 c] (fun w => runExpressions p next w index) (parameterEnv v x) := by
  have hnear := programDomain_eventually p next (parameterEnv v) x
    (fun i => (parameterEnv_contDiffAt v x 0 i).continuousAt) hdom
  have heq : (fun y => higherDerivative [embed3 a, embed3 b]
      (fun w => runExpressions p next w index) (parameterEnv v y)) =ᶠ[𝓝 x]
      (fun y => higherDerivative [embed3 b, embed3 a]
        (fun w => runExpressions p next w index) (parameterEnv v y)) := by
    filter_upwards [hnear] with y hy
    exact higherDerivative_swap_last [] p next index v y a b hwell hy
  have hline : ContinuousAt (fun t : ℝ => x + t • c) 0 := by fun_prop
  have h := (heq.comp_tendsto (by simpa using hline.tendsto)).deriv_eq
  simp only [Function.comp_def, higherDerivative_parameter_affine, zero_smul, add_zero] at h
  exact h

def sortedTriple3 (i j k : Fin 3) : Fin 3 × Fin 3 × Fin 3 :=
  (min (min i j) k, max (min i j) (min (max i j) k), max (max i j) k)

set_option maxHeartbeats 1000000 in
/-- Third derivatives may be stored only once for each of the ten sorted
triples, as in the archive. This uses smoothness, not a formal-jet symmetry assumption. -/
theorem higherDerivative_three_sorted (p : ExpressionProgram) (next index : Nat)
    (v : Nat → ℝ) (x : Parameters3) (hwell : wellFormed p next = true)
    (hdom : programDomain p next (parameterEnv v x)) (i j k : Fin 3) :
    higherDerivative [embed3 (basis3 i), embed3 (basis3 j), embed3 (basis3 k)]
        (fun w => runExpressions p next w index) (parameterEnv v x) =
      let sorted := sortedTriple3 i j k
      higherDerivative [embed3 (basis3 sorted.1), embed3 (basis3 sorted.2.1), embed3 (basis3 sorted.2.2)]
        (fun w => runExpressions p next w index) (parameterEnv v x) := by
  have hs (a b c : Fin 3) := higherDerivative_swap_last [embed3 (basis3 a)] p next index v x
    (basis3 b) (basis3 c) hwell hdom
  have hf (a b c : Fin 3) := higherDerivative_swap_first_of_three p next index v x
    (basis3 a) (basis3 b) (basis3 c) hwell hdom
  simp only [List.cons_append, List.nil_append] at hs
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [sortedTriple3]
  all_goals first
    | rfl
    | exact hs _ _ _
    | exact hf _ _ _
    | exact (hf _ _ _).trans (hs _ _ _)
    | exact (hs _ _ _).trans (hf _ _ _)
    | exact (hf _ _ _).trans ((hs _ _ _).trans (hf _ _ _))

#print axioms higherDerivative_contDiffAt
#print axioms higherDerivative_box_variation
#print axioms program_box_meanLower
#print axioms higherDerivative_three_sorted

end Smale7

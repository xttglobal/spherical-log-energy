/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale7.DerivativeIntervals

/-! Actual mixed directional derivatives of checked straight-line programs.
The neighborhood argument is essential: formal differentiation at one point
alone does not justify differentiating the result again. -/

namespace Smale7

open scoped Topology
open LeanCert.Core LeanCert.Engine

theorem Expression.continuousAt_eval {α : Type*} [TopologicalSpace α]
    (e : Expression) (env : α → Nat → ℝ) (t : α)
    (hin : ∀ i, ContinuousAt (fun s => env s i) t) (hdom : e.domain (env t)) :
    ContinuousAt (fun s => e.eval (env s)) t := by
  induction e with
  | constant _ => exact continuousAt_const
  | var i => exact hin i
  | add a b ha hb => exact (ha hdom.1).add (hb hdom.2)
  | mul a b ha hb => exact (ha hdom.1).mul (hb hdom.2)
  | neg a ha => exact (ha hdom).neg
  | inv a ha => exact (ha hdom.1).inv₀ hdom.2
  | sin a ha => exact Real.continuous_sin.continuousAt.comp (ha hdom)
  | cos a ha => exact Real.continuous_cos.continuousAt.comp (ha hdom)
  | log a ha => exact (ha hdom.1).log hdom.2

theorem Expression.domain_eventually {α : Type*} [TopologicalSpace α]
    (e : Expression) (env : α → Nat → ℝ) (t : α)
    (hin : ∀ i, ContinuousAt (fun s => env s i) t) (hdom : e.domain (env t)) :
    ∀ᶠ s in 𝓝 t, e.domain (env s) := by
  induction e with
  | constant _ => exact Filter.Eventually.of_forall (fun _ => trivial)
  | var _ => exact Filter.Eventually.of_forall (fun _ => trivial)
  | add a b ha hb => exact (ha hdom.1).and (hb hdom.2)
  | mul a b ha hb => exact (ha hdom.1).and (hb hdom.2)
  | neg a ha => exact ha hdom
  | sin a ha => exact ha hdom
  | cos a ha => exact ha hdom
  | inv a ha =>
      exact (ha hdom.1).and
        ((a.continuousAt_eval env t hin hdom.1).eventually_ne hdom.2)
  | log a ha =>
      exact (ha hdom.1).and
        ((a.continuousAt_eval env t hin hdom.1).eventually_ne hdom.2)

theorem programDomain_eventually {α : Type*} [TopologicalSpace α]
    (p : ExpressionProgram) (next : Nat) (env : α → Nat → ℝ) (t : α)
    (hin : ∀ i, ContinuousAt (fun s => env s i) t)
    (hdom : programDomain p next (env t)) :
    ∀ᶠ s in 𝓝 t, programDomain p next (env s) := by
  induction p generalizing next env with
  | nil => exact Filter.Eventually.of_forall (fun _ => trivial)
  | cons e rest ih =>
      have hhead := e.domain_eventually env t hin hdom.1
      have hnext : ∀ i, ContinuousAt
          (fun s => Function.update (env s) next (e.eval (env s)) i) t := by
        intro i
        by_cases hi : i = next
        · subst i
          simpa only [Function.update_self] using
            e.continuousAt_eval env t hin hdom.1
        · simpa only [Function.update_of_ne hi] using hin i
      exact hhead.and (ih (next + 1)
        (fun s => Function.update (env s) next (e.eval (env s))) hnext hdom.2)

def affineEnv (v d : Nat → ℝ) (t : ℝ) : Nat → ℝ := fun i => v i + t * d i

@[simp] theorem affineEnv_zero (v d : Nat → ℝ) : affineEnv v d 0 = v := by
  funext i
  simp [affineEnv]

theorem continuous_affineEnv (v d : Nat → ℝ) : Continuous (affineEnv v d) := by
  apply continuous_pi
  intro i
  exact continuous_const.add (continuous_id.mul continuous_const)

theorem affineEnv_hasDerivAt (v d : Nat → ℝ) (t : ℝ) (i : Nat) :
    HasDerivAt (fun s => affineEnv v d s i) (d i) t := by
  simpa only [affineEnv, mul_zero, one_mul, add_zero, zero_add] using
    (hasDerivAt_const t (v i)).fun_add
      ((hasDerivAt_id' t).fun_mul (hasDerivAt_const t (d i)))

noncomputable def directionalDerivative (d : Nat → ℝ)
    (f : (Nat → ℝ) → ℝ) (v : Nat → ℝ) : ℝ :=
  deriv (fun t => f (affineEnv v d t)) 0

theorem directionalDerivative_eq_of_eventuallyEq (d : Nat → ℝ)
    {f g : (Nat → ℝ) → ℝ} {v : Nat → ℝ} (h : f =ᶠ[𝓝 v] g) :
    directionalDerivative d f v = directionalDerivative d g v := by
  have ht : Filter.Tendsto (affineEnv v d) (𝓝 0) (𝓝 v) := by
    simpa only [ContinuousAt, affineEnv_zero] using
      (continuous_affineEnv v d).continuousAt (x := 0)
  exact (h.comp_tendsto ht).deriv_eq

theorem directionalDerivative_eventuallyEq (d : Nat → ℝ)
    {f g : (Nat → ℝ) → ℝ} {v : Nat → ℝ} (h : f =ᶠ[𝓝 v] g) :
    directionalDerivative d f =ᶠ[𝓝 v] directionalDerivative d g := by
  filter_upwards [h.eventually_nhds] with w hw
  exact directionalDerivative_eq_of_eventuallyEq d hw

/-- Directions are applied from left to right, including repetitions. -/
noncomputable def higherDerivative : List (Nat → ℝ) →
    ((Nat → ℝ) → ℝ) → ((Nat → ℝ) → ℝ)
  | [], f => f
  | d :: ds, f => higherDerivative ds (directionalDerivative d f)

theorem higherDerivative_eq_of_eventuallyEq (ds : List (Nat → ℝ))
    {f g : (Nat → ℝ) → ℝ} {v : Nat → ℝ} (h : f =ᶠ[𝓝 v] g) :
    higherDerivative ds f v = higherDerivative ds g v := by
  induction ds generalizing f g with
  | nil => exact h.eq_of_nhds
  | cons d ds ih => exact ih (directionalDerivative_eventuallyEq d h)

def liftDirection (d : Nat → ℝ) : Nat → ℝ := interleave d (fun _ => 0)

theorem affineEnv_interleave (v d e : Nat → ℝ) (t : ℝ) :
    affineEnv (interleave v d) (liftDirection e) t = interleave (affineEnv v e t) d := by
  funext i
  by_cases hi : i % 2 = 0 <;> simp [affineEnv, liftDirection, interleave, hi]

theorem higherDerivative_interleave (ds : List (Nat → ℝ))
    (f : (Nat → ℝ) → ℝ) (v d : Nat → ℝ) :
    higherDerivative ds (fun w => f (interleave w d)) v =
      higherDerivative (ds.map liftDirection) f (interleave v d) := by
  induction ds generalizing f v with
  | nil => rfl
  | cons e es ih =>
      have he : directionalDerivative e (fun w => f (interleave w d)) =
          (fun w => directionalDerivative (liftDirection e) f (interleave w d)) := by
        funext w
        simp only [directionalDerivative, affineEnv_interleave]
      simp only [higherDerivative, List.map_cons]
      rw [he]
      exact ih (directionalDerivative (liftDirection e) f) v

def repeatedDual : Nat → ExpressionProgram → ExpressionProgram
  | 0, p => p
  | k + 1, p => repeatedDual k (dualProgram p)

def repeatedInputCount : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => repeatedInputCount k (2 * n)

def repeatedOutputIndex : Nat → Nat → Nat
  | 0, i => i
  | k + 1, i => repeatedOutputIndex k (2 * i + 1)

def jetInput (ds : List (Nat → ℝ)) (v : Nat → ℝ) : Nat → ℝ :=
  match ds with
  | [] => v
  | d :: rest => jetInput (rest.map liftDirection) (interleave v d)
termination_by ds.length
decreasing_by simp_wf

/-- A valid checked domain of the final circuit identifies its output with
the actual mixed derivative. Intermediate domain facts are recovered from
that final check, and equality holds in neighborhoods before differentiation. -/
theorem higherDerivative_correct (order : Nat) (ds : List (Nat → ℝ))
    (p : ExpressionProgram) (next : Nat) (v : Nat → ℝ) (index : Nat)
    (hlen : ds.length = order) (hwell : wellFormed p next = true)
    (hdom : programDomain (repeatedDual order p) (repeatedInputCount order next)
      (jetInput ds v)) :
    programDomain p next v ∧
      higherDerivative ds (fun w => runExpressions p next w index) v =
        runExpressions (repeatedDual order p) (repeatedInputCount order next)
          (jetInput ds v) (repeatedOutputIndex order index) := by
  induction order generalizing ds p next v index with
  | zero =>
      cases ds with
      | nil =>
          constructor
          · simpa only [repeatedDual, repeatedInputCount, jetInput] using hdom
          · simp only [repeatedDual, repeatedInputCount, jetInput,
              higherDerivative, repeatedOutputIndex]
      | cons d ds => simp at hlen
  | succ order ih =>
      cases ds with
      | nil => simp at hlen
      | cons d ds =>
          have hlen' : (ds.map liftDirection).length = order := by simpa using hlen
          have hdom' : programDomain (repeatedDual order (dualProgram p))
              (repeatedInputCount order (2 * next))
              (jetInput (ds.map liftDirection) (interleave v d)) := by
            simpa only [repeatedDual, repeatedInputCount, jetInput] using hdom
          have hi := ih (ds.map liftDirection) (dualProgram p) (2 * next)
            (interleave v d) (2 * index + 1) hlen'
            (wellFormed_dualProgram p next hwell) hdom'
          have hp := programDomain_of_dual p next v d hwell hi.1
          refine ⟨hp, ?_⟩
          have hnear := programDomain_eventually p next (fun w : Nat → ℝ => w) v
            (fun i => (continuous_apply i).continuousAt) hp
          have heq : directionalDerivative d (fun w => runExpressions p next w index) =ᶠ[𝓝 v]
              (fun w => runExpressions (dualProgram p) (2 * next)
                (interleave w d) (2 * index + 1)) := by
            filter_upwards [hnear] with w hw
            have hd := dualProgram_hasDerivAt p next (affineEnv w d) d 0
              (affineEnv_hasDerivAt w d 0) (by simpa using hw) hwell index
            simpa only [directionalDerivative, affineEnv_zero] using hd.deriv
          change higherDerivative ds (directionalDerivative d
            (fun w => runExpressions p next w index)) v = _
          rw [higherDerivative_eq_of_eventuallyEq ds heq,
            higherDerivative_interleave ds
              (fun w => runExpressions (dualProgram p) (2 * next) w (2 * index + 1)) v d]
          simpa only [repeatedDual, repeatedInputCount, jetInput, repeatedOutputIndex] using hi.2

theorem higherDerivative_mem_of_check (cfg : DyadicConfig) (hprec : cfg.precision ≤ 0)
    (ds : List (Nat → ℝ)) (p : ExpressionProgram) (next : Nat)
    (input output : Array IntervalDyadic) (v : Nat → ℝ)
    (hsize : input.size = repeatedInputCount ds.length next)
    (hmem : envMemDyadic (jetInput ds v) (arrayEnv input))
    (hwell : wellFormed p next = true)
    (hcheck : runExpressionArray cfg (repeatedDual ds.length p) input = some output)
    (index : Nat) :
    higherDerivative ds (fun w => runExpressions p next w index) v ∈
      arrayEnv output (repeatedOutputIndex ds.length index) := by
  have hresult := runExpressionArray_correct cfg hprec (repeatedDual ds.length p)
    (jetInput ds v) input output hmem hcheck
  rw [hsize] at hresult
  have hd := higherDerivative_correct ds.length ds p next v index rfl hwell hresult.2
  rw [hd.2]
  exact hresult.1 _

#print axioms programDomain_eventually
#print axioms higherDerivative_correct
#print axioms higherDerivative_mem_of_check

end Smale7

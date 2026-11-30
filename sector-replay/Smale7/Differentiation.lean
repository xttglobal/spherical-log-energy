/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanCert.Core.Expr
import LeanCert.Core.Support
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Symbolic forward differentiation for precisely the operations in c07. -/

namespace Smale7

open LeanCert.Core

inductive Expression where
  | constant (q : ℚ)
  | var (i : Nat)
  | add (a b : Expression)
  | mul (a b : Expression)
  | neg (a : Expression)
  | inv (a : Expression)
  | sin (a : Expression)
  | cos (a : Expression)
  | log (a : Expression)
  deriving Repr

def Expression.toExpr : Expression → Expr
  | .constant q => .const q
  | .var i => .var i
  | .add a b => .add a.toExpr b.toExpr
  | .mul a b => .mul a.toExpr b.toExpr
  | .neg a => .neg a.toExpr
  | .inv a => .inv a.toExpr
  | .sin a => .sin a.toExpr
  | .cos a => .cos a.toExpr
  | .log a => .log a.toExpr

theorem Expression.supported (e : Expression) : ExprSupportedWithInv e.toExpr := by
  induction e with
  | constant q => exact .const q
  | var i => exact .var i
  | add _ _ ha hb => exact .add ha hb
  | mul _ _ ha hb => exact .mul ha hb
  | neg _ ha => exact .neg ha
  | inv _ ha => exact .inv ha
  | sin _ ha => exact .sin ha
  | cos _ ha => exact .cos ha
  | log _ ha => exact .log ha

noncomputable def Expression.eval : Expression → (Nat → ℝ) → ℝ
  | .constant q, _ => q
  | .var i, env => env i
  | .add a b, env => a.eval env + b.eval env
  | .mul a b, env => a.eval env * b.eval env
  | .neg a, env => -a.eval env
  | .inv a, env => (a.eval env)⁻¹
  | .sin a, env => Real.sin (a.eval env)
  | .cos a, env => Real.cos (a.eval env)
  | .log a, env => Real.log (a.eval env)

theorem Expression.eval_eq (e : Expression) (env : Nat → ℝ) :
    e.eval env = Expr.eval env e.toExpr := by
  induction e <;> simp_all [Expression.eval, Expression.toExpr]

def Expression.rename (f : Nat → Nat) : Expression → Expression
  | .constant q => .constant q
  | .var i => .var (f i)
  | .add a b => .add (a.rename f) (b.rename f)
  | .mul a b => .mul (a.rename f) (b.rename f)
  | .neg a => .neg (a.rename f)
  | .inv a => .inv (a.rename f)
  | .sin a => .sin (a.rename f)
  | .cos a => .cos (a.rename f)
  | .log a => .log (a.rename f)

theorem Expression.eval_rename (e : Expression) (f : Nat → Nat) (env : Nat → ℝ) :
    (e.rename f).eval env = e.eval (fun i => env (f i)) := by
  induction e <;> simp_all [Expression.rename, Expression.eval]

def interleave (values derivatives : Nat → ℝ) (i : Nat) : ℝ :=
  if i % 2 = 0 then values (i / 2) else derivatives (i / 2)

@[simp] theorem interleave_even (v d : Nat → ℝ) (i : Nat) :
    interleave v d (2 * i) = v i := by
  simp [interleave]

@[simp] theorem interleave_odd (v d : Nat → ℝ) (i : Nat) :
    interleave v d (2 * i + 1) = d i := by
  have hmod : (2 * i + 1) % 2 = 1 := by omega
  have hdiv : (2 * i + 1) / 2 = i := by omega
  simp [interleave, hmod, hdiv]

def Expression.valueExpr (e : Expression) : Expression := e.rename (2 * ·)

@[simp] theorem Expression.eval_valueExpr (e : Expression) (v d : Nat → ℝ) :
    e.valueExpr.eval (interleave v d) = e.eval v := by
  simp [Expression.valueExpr, Expression.eval_rename]

def Expression.derivativeExpr : Expression → Expression
  | .constant _ => .constant 0
  | .var i => .var (2 * i + 1)
  | .add a b => .add a.derivativeExpr b.derivativeExpr
  | .mul a b => .add (.mul a.derivativeExpr b.valueExpr)
      (.mul a.valueExpr b.derivativeExpr)
  | .neg a => .neg a.derivativeExpr
  | .inv a => .neg (.mul a.derivativeExpr (.mul (.inv a.valueExpr) (.inv a.valueExpr)))
  | .sin a => .mul (.cos a.valueExpr) a.derivativeExpr
  | .cos a => .mul (.neg (.sin a.valueExpr)) a.derivativeExpr
  | .log a => .mul a.derivativeExpr (.inv a.valueExpr)

noncomputable def Expression.domain : Expression → (Nat → ℝ) → Prop
  | .constant _, _ => True
  | .var _, _ => True
  | .add a b, env => a.domain env ∧ b.domain env
  | .mul a b, env => a.domain env ∧ b.domain env
  | .neg a, env => a.domain env
  | .inv a, env => a.domain env ∧ a.eval env ≠ 0
  | .sin a, env => a.domain env
  | .cos a, env => a.domain env
  | .log a, env => a.domain env ∧ a.eval env ≠ 0

theorem Expression.hasDerivAt_eval (e : Expression) (env : ℝ → Nat → ℝ)
    (derivatives : Nat → ℝ) (t : ℝ)
    (hinputs : ∀ i, HasDerivAt (fun s => env s i) (derivatives i) t)
    (hdom : e.domain (env t)) :
    HasDerivAt (fun s => e.eval (env s))
      (e.derivativeExpr.eval (interleave (env t) derivatives)) t := by
  induction e with
  | constant q =>
      simpa [Expression.eval, Expression.derivativeExpr] using (hasDerivAt_const t (q : ℝ))
  | var i =>
      simpa [Expression.eval, Expression.derivativeExpr] using hinputs i
  | add a b ha hb =>
      simpa [Expression.eval, Expression.derivativeExpr] using (ha hdom.1).fun_add (hb hdom.2)
  | mul a b ha hb =>
      simpa [Expression.eval, Expression.derivativeExpr] using (ha hdom.1).fun_mul (hb hdom.2)
  | neg a ha =>
      simpa [Expression.eval, Expression.derivativeExpr] using (ha hdom).fun_neg
  | inv a ha =>
      simpa [Expression.eval, Expression.derivativeExpr, div_eq_mul_inv, pow_two, mul_inv_rev]
        using (ha hdom.1).fun_inv hdom.2
  | sin a ha =>
      simpa [Expression.eval, Expression.derivativeExpr] using (ha hdom).sin
  | cos a ha =>
      simpa [Expression.eval, Expression.derivativeExpr] using (ha hdom).cos
  | log a ha =>
      simpa [Expression.eval, Expression.derivativeExpr, div_eq_mul_inv] using (ha hdom.1).log hdom.2

#print axioms Expression.hasDerivAt_eval

def coordinateDerivative (j i : Nat) : ℝ := if i = j then 1 else 0

def Expression.partialExpr (j : Nat) : Expression → Expression
  | .constant _ => .constant 0
  | .var i => .constant (if i = j then 1 else 0)
  | .add a b => .add (a.partialExpr j) (b.partialExpr j)
  | .mul a b => .add (.mul (a.partialExpr j) b) (.mul a (b.partialExpr j))
  | .neg a => .neg (a.partialExpr j)
  | .inv a => .neg (.mul (a.partialExpr j) (.mul (.inv a) (.inv a)))
  | .sin a => .mul (.cos a) (a.partialExpr j)
  | .cos a => .mul (.neg (.sin a)) (a.partialExpr j)
  | .log a => .mul (a.partialExpr j) (.inv a)

theorem Expression.eval_partialExpr (e : Expression) (j : Nat) (env : Nat → ℝ) :
    (e.partialExpr j).eval env =
      e.derivativeExpr.eval (interleave env (coordinateDerivative j)) := by
  induction e with
  | var i =>
      by_cases h : i = j <;>
        simp [Expression.partialExpr, Expression.derivativeExpr, Expression.eval,
          coordinateDerivative, h]
  | _ => simp_all [Expression.partialExpr, Expression.derivativeExpr, Expression.eval]

/-- Differentiation creates no additional singularities. This also applies to
repeated partial derivatives, needed for Hessian and third-derivative bounds. -/
theorem Expression.domain_partialExpr (e : Expression) (j : Nat) (env : Nat → ℝ)
    (h : e.domain env) : (e.partialExpr j).domain env := by
  induction e <;> simp_all [Expression.partialExpr, Expression.domain]

theorem Expression.hasDerivAt_partialExpr (e : Expression) (j : Nat) (env : Nat → ℝ)
    (hdom : e.domain env) :
    HasDerivAt (fun t => e.eval (Function.update env j t))
      ((e.partialExpr j).eval env) (env j) := by
  have hinputs : ∀ i, HasDerivAt (fun t => Function.update env j t i)
      (coordinateDerivative j i) (env j) := by
    intro i
    by_cases h : i = j
    · subst i
      simpa [coordinateDerivative] using hasDerivAt_id' (env j)
    · simpa [coordinateDerivative, Function.update_of_ne h, h] using
        hasDerivAt_const (env j) (env i)
  have h := e.hasDerivAt_eval (fun t => Function.update env j t)
    (coordinateDerivative j) (env j) hinputs (by simpa using hdom)
  simpa [← Expression.eval_partialExpr] using h

theorem Expression.partialExpr_eq_deriv (e : Expression) (j : Nat) (env : Nat → ℝ)
    (hdom : e.domain env) :
    (e.partialExpr j).eval env =
      deriv (fun t => e.eval (Function.update env j t)) (env j) :=
  (e.hasDerivAt_partialExpr j env hdom).deriv.symm

#print axioms Expression.hasDerivAt_partialExpr
#print axioms Expression.domain_partialExpr

end Smale7

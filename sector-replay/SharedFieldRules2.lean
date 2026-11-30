/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import JetRange
open Smale7 Smale7.C07 LeanCert.Core LeanCert.Engine SectorJet

set_option maxHeartbeats 0
set_option maxRecDepth 32768

namespace SectorJet.Fields2
private def optadd (x y : Option IntervalDyadic) : Option IntervalDyadic := do
  let a ← x
  let b ← y
  return (IntervalDyadic.add a b).roundOut evaluationConfig.precision
private def optmul (x y : Option IntervalDyadic) : Option IntervalDyadic := do
  let a ← x
  let b ← y
  return (IntervalDyadic.mul a b).roundOut evaluationConfig.precision
private def optneg (x : Option IntervalDyadic) : Option IntervalDyadic := do
  let a ← x
  return IntervalDyadic.neg a
private def optinv (x : Option IntervalDyadic) : Option IntervalDyadic := do
  let a ← x
  if 0 < a.lo.toRat ∨ a.hi.toRat < 0 then some (invIntervalDyadic a evaluationConfig) else none
private def optlog (x : Option IntervalDyadic) : Option IntervalDyadic := do
  let a ← x
  if 0 < a.lo.toRat then some (logIntervalDyadic a evaluationConfig) else none
private def optSame (v : Option IntervalDyadic) (out : IntervalDyadic) : Bool :=
  match v with | some a => same a out | none => false
private theorem gateOpt (W : ℕ → IntervalDyadic) (i : ℕ) (e : Expression) :
    gate W i e = optSame (e.evalChecked evaluationConfig W) (W i) := by
  cases he : e.evalChecked evaluationConfig W <;> simp [gate,optSame,he]
private theorem evvar (W : ℕ → IntervalDyadic) (r : ℕ) :
    (Expression.var r).evalChecked evaluationConfig W = some (W r) := rfl
private theorem evadd (W : ℕ → IntervalDyadic) (a b : Expression) :
    (Expression.add a b).evalChecked evaluationConfig W = optadd (a.evalChecked evaluationConfig W) (b.evalChecked evaluationConfig W) := by
  cases ha : a.evalChecked evaluationConfig W <;> cases hb : b.evalChecked evaluationConfig W <;> simp [Expression.evalChecked,optadd,ha,hb]
private theorem evmul (W : ℕ → IntervalDyadic) (a b : Expression) :
    (Expression.mul a b).evalChecked evaluationConfig W = optmul (a.evalChecked evaluationConfig W) (b.evalChecked evaluationConfig W) := by
  cases ha : a.evalChecked evaluationConfig W <;> cases hb : b.evalChecked evaluationConfig W <;> simp [Expression.evalChecked,optmul,ha,hb]
private theorem evneg (W : ℕ → IntervalDyadic) (a : Expression) :
    (Expression.neg a).evalChecked evaluationConfig W = optneg (a.evalChecked evaluationConfig W) := by
  cases ha : a.evalChecked evaluationConfig W <;> simp [Expression.evalChecked,optneg,ha]
private theorem evinv (W : ℕ → IntervalDyadic) (a : Expression) :
    (Expression.inv a).evalChecked evaluationConfig W = optinv (a.evalChecked evaluationConfig W) := by
  cases ha : a.evalChecked evaluationConfig W <;> simp [Expression.evalChecked,optinv,ha]
private theorem evlog (W : ℕ → IntervalDyadic) (a : Expression) :
    (Expression.log a).evalChecked evaluationConfig W = optlog (a.evalChecked evaluationConfig W) := by
  cases ha : a.evalChecked evaluationConfig W <;> simp [Expression.evalChecked,optlog,ha]
def full (W : ℕ → IntervalDyadic) (i : ℕ) : Instruction → Bool
  | .constant q =>
    let v0 := IntervalDyadic.ofIntervalRat (IntervalRat.singleton q) evaluationConfig.precision
    let v1 := IntervalDyadic.ofIntervalRat (IntervalRat.singleton 0) evaluationConfig.precision
    (same v0 (W (4*i+0)) && (same v1 (W (4*i+1)) && (same v1 (W (4*i+2)) && (same v1 (W (4*i+3)) && true))))
  | .copy a =>
    let v0 := W (2*(2*a))
    let v1 := W (2*(2*a)+1)
    let v2 := W (2*(2*a+1))
    let v3 := W (2*(2*a+1)+1)
    (same v0 (W (4*i+0)) && (same v1 (W (4*i+1)) && (same v2 (W (4*i+2)) && (same v3 (W (4*i+3)) && true))))
  | .add a b =>
    let v0 := W (2*(2*a))
    let v1 := W (2*(2*b))
    let v2 := (IntervalDyadic.add v0 v1).roundOut evaluationConfig.precision
    let v3 := W (2*(2*a)+1)
    let v4 := W (2*(2*b)+1)
    let v5 := (IntervalDyadic.add v3 v4).roundOut evaluationConfig.precision
    let v6 := W (2*(2*a+1))
    let v7 := W (2*(2*b+1))
    let v8 := (IntervalDyadic.add v6 v7).roundOut evaluationConfig.precision
    let v9 := W (2*(2*a+1)+1)
    let v10 := W (2*(2*b+1)+1)
    let v11 := (IntervalDyadic.add v9 v10).roundOut evaluationConfig.precision
    (same v2 (W (4*i+0)) && (same v5 (W (4*i+1)) && (same v8 (W (4*i+2)) && (same v11 (W (4*i+3)) && true))))
  | .mul a b =>
    let v0 := W (2*(2*a))
    let v1 := W (2*(2*b))
    let v2 := (IntervalDyadic.mul v0 v1).roundOut evaluationConfig.precision
    let v3 := W (2*(2*a)+1)
    let v4 := (IntervalDyadic.mul v3 v1).roundOut evaluationConfig.precision
    let v5 := W (2*(2*b)+1)
    let v6 := (IntervalDyadic.mul v0 v5).roundOut evaluationConfig.precision
    let v7 := (IntervalDyadic.add v4 v6).roundOut evaluationConfig.precision
    let v8 := W (2*(2*a+1))
    let v9 := (IntervalDyadic.mul v8 v1).roundOut evaluationConfig.precision
    let v10 := W (2*(2*b+1))
    let v11 := (IntervalDyadic.mul v0 v10).roundOut evaluationConfig.precision
    let v12 := (IntervalDyadic.add v9 v11).roundOut evaluationConfig.precision
    let v13 := W (2*(2*a+1)+1)
    let v14 := (IntervalDyadic.mul v13 v1).roundOut evaluationConfig.precision
    let v15 := (IntervalDyadic.mul v8 v5).roundOut evaluationConfig.precision
    let v16 := (IntervalDyadic.add v14 v15).roundOut evaluationConfig.precision
    let v17 := (IntervalDyadic.mul v3 v10).roundOut evaluationConfig.precision
    let v18 := W (2*(2*b+1)+1)
    let v19 := (IntervalDyadic.mul v0 v18).roundOut evaluationConfig.precision
    let v20 := (IntervalDyadic.add v17 v19).roundOut evaluationConfig.precision
    let v21 := (IntervalDyadic.add v16 v20).roundOut evaluationConfig.precision
    (same v2 (W (4*i+0)) && (same v7 (W (4*i+1)) && (same v12 (W (4*i+2)) && (same v21 (W (4*i+3)) && true))))
  | .neg a =>
    let v0 := W (2*(2*a))
    let v1 := IntervalDyadic.neg v0
    let v2 := W (2*(2*a)+1)
    let v3 := IntervalDyadic.neg v2
    let v4 := W (2*(2*a+1))
    let v5 := IntervalDyadic.neg v4
    let v6 := W (2*(2*a+1)+1)
    let v7 := IntervalDyadic.neg v6
    (same v1 (W (4*i+0)) && (same v3 (W (4*i+1)) && (same v5 (W (4*i+2)) && (same v7 (W (4*i+3)) && true))))
  | .inv a =>
    let v0 := some (W (2*(2*a)))
    let v1 := optinv v0
    let v2 := some (W (2*(2*a)+1))
    let v3 := optmul v1 v1
    let v4 := optmul v2 v3
    let v5 := optneg v4
    let v6 := some (W (2*(2*a+1)))
    let v7 := optmul v6 v3
    let v8 := optneg v7
    let v9 := some (W (2*(2*a+1)+1))
    let v10 := optmul v9 v3
    let v11 := optmul v5 v1
    let v12 := optmul v1 v5
    let v13 := optadd v11 v12
    let v14 := optmul v6 v13
    let v15 := optadd v10 v14
    let v16 := optneg v15
    (optSame v1 (W (4*i+0)) && (optSame v5 (W (4*i+1)) && (optSame v8 (W (4*i+2)) && (optSame v16 (W (4*i+3)) && true))))
  | .sin a =>
    let v0 := W (2*(2*a))
    let v1 := sinEndpointsDyadic v0 evaluationConfig
    let v2 := cosEndpointsDyadic v0 evaluationConfig
    let v3 := W (2*(2*a)+1)
    let v4 := (IntervalDyadic.mul v2 v3).roundOut evaluationConfig.precision
    let v5 := W (2*(2*a+1))
    let v6 := (IntervalDyadic.mul v2 v5).roundOut evaluationConfig.precision
    let v7 := IntervalDyadic.neg v1
    let v8 := (IntervalDyadic.mul v7 v3).roundOut evaluationConfig.precision
    let v9 := (IntervalDyadic.mul v8 v5).roundOut evaluationConfig.precision
    let v10 := W (2*(2*a+1)+1)
    let v11 := (IntervalDyadic.mul v2 v10).roundOut evaluationConfig.precision
    let v12 := (IntervalDyadic.add v9 v11).roundOut evaluationConfig.precision
    (same v1 (W (4*i+0)) && (same v4 (W (4*i+1)) && (same v6 (W (4*i+2)) && (same v12 (W (4*i+3)) && true))))
  | .cos a =>
    let v0 := W (2*(2*a))
    let v1 := cosEndpointsDyadic v0 evaluationConfig
    let v2 := sinEndpointsDyadic v0 evaluationConfig
    let v3 := IntervalDyadic.neg v2
    let v4 := W (2*(2*a)+1)
    let v5 := (IntervalDyadic.mul v3 v4).roundOut evaluationConfig.precision
    let v6 := W (2*(2*a+1))
    let v7 := (IntervalDyadic.mul v3 v6).roundOut evaluationConfig.precision
    let v8 := (IntervalDyadic.mul v1 v4).roundOut evaluationConfig.precision
    let v9 := IntervalDyadic.neg v8
    let v10 := (IntervalDyadic.mul v9 v6).roundOut evaluationConfig.precision
    let v11 := W (2*(2*a+1)+1)
    let v12 := (IntervalDyadic.mul v3 v11).roundOut evaluationConfig.precision
    let v13 := (IntervalDyadic.add v10 v12).roundOut evaluationConfig.precision
    (same v1 (W (4*i+0)) && (same v5 (W (4*i+1)) && (same v7 (W (4*i+2)) && (same v13 (W (4*i+3)) && true))))
  | .log a =>
    let v0 := some (W (2*(2*a)))
    let v1 := optlog v0
    let v2 := some (W (2*(2*a)+1))
    let v3 := optinv v0
    let v4 := optmul v2 v3
    let v5 := some (W (2*(2*a+1)))
    let v6 := optmul v5 v3
    let v7 := some (W (2*(2*a+1)+1))
    let v8 := optmul v7 v3
    let v9 := optmul v3 v3
    let v10 := optmul v2 v9
    let v11 := optneg v10
    let v12 := optmul v5 v11
    let v13 := optadd v8 v12
    (optSame v1 (W (4*i+0)) && (optSame v4 (W (4*i+1)) && (optSame v6 (W (4*i+2)) && (optSame v13 (W (4*i+3)) && true))))
private theorem rawinv (W : ℕ → IntervalDyadic) (i a : ℕ) :
    register W 2 i (.inv a) = (gate W (4*i+0) (.inv (.var (2*(2*a)))) && (gate W (4*i+1) (.neg (.mul (.var (2*(2*a)+1)) (.mul (.inv (.var (2*(2*a)))) (.inv (.var (2*(2*a))))))) && (gate W (4*i+2) (.neg (.mul (.var (2*(2*a+1))) (.mul (.inv (.var (2*(2*a)))) (.inv (.var (2*(2*a))))))) && (gate W (4*i+3) (.neg (.add (.mul (.var (2*(2*a+1)+1)) (.mul (.inv (.var (2*(2*a)))) (.inv (.var (2*(2*a)))))) (.mul (.var (2*(2*a+1))) (.add (.mul (.neg (.mul (.var (2*(2*a)+1)) (.mul (.inv (.var (2*(2*a)))) (.inv (.var (2*(2*a))))))) (.inv (.var (2*(2*a))))) (.mul (.inv (.var (2*(2*a)))) (.neg (.mul (.var (2*(2*a)+1)) (.mul (.inv (.var (2*(2*a)))) (.inv (.var (2*(2*a)))))))))))) && true)))) := rfl
private theorem rawlog (W : ℕ → IntervalDyadic) (i a : ℕ) :
    register W 2 i (.log a) = (gate W (4*i+0) (.log (.var (2*(2*a)))) && (gate W (4*i+1) (.mul (.var (2*(2*a)+1)) (.inv (.var (2*(2*a))))) && (gate W (4*i+2) (.mul (.var (2*(2*a+1))) (.inv (.var (2*(2*a))))) && (gate W (4*i+3) (.add (.mul (.var (2*(2*a+1)+1)) (.inv (.var (2*(2*a))))) (.mul (.var (2*(2*a+1))) (.neg (.mul (.var (2*(2*a)+1)) (.mul (.inv (.var (2*(2*a)))) (.inv (.var (2*(2*a))))))))) && true)))) := rfl
theorem full_eq (W : ℕ → IntervalDyadic) (i : ℕ) (s : Instruction) : full W i s = register W 2 i s := by
  cases s with
  | inv a => rw [rawinv]; simp only [full,gateOpt,evvar,evinv,evadd,evmul,evneg]
  | log a => rw [rawlog]; simp only [full,gateOpt,evvar,evinv,evlog,evadd,evmul,evneg]
  | _ => rfl
def f0 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) : Instruction → Bool
  | .constant q =>
    let v0 := IntervalDyadic.ofIntervalRat (IntervalRat.singleton q) evaluationConfig.precision
    same v0 (G i 0)
  | .copy a =>
    let v0 := G a 0
    same v0 (G i 0)
  | .add a b =>
    let v0 := G a 0
    let v1 := G b 0
    let v2 := (IntervalDyadic.add v0 v1).roundOut evaluationConfig.precision
    same v2 (G i 0)
  | .mul a b =>
    let v0 := G a 0
    let v1 := G b 0
    let v2 := (IntervalDyadic.mul v0 v1).roundOut evaluationConfig.precision
    same v2 (G i 0)
  | .neg a =>
    let v0 := G a 0
    let v1 := IntervalDyadic.neg v0
    same v1 (G i 0)
  | .inv a =>
    let v0 := some (G a 0)
    let v1 := optinv v0
    optSame v1 (G i 0)
  | .sin a =>
    let v0 := G a 0
    let v1 := sinEndpointsDyadic v0 evaluationConfig
    same v1 (G i 0)
  | .cos a =>
    let v0 := G a 0
    let v1 := cosEndpointsDyadic v0 evaluationConfig
    same v1 (G i 0)
  | .log a =>
    let v0 := some (G a 0)
    let v1 := optlog v0
    optSame v1 (G i 0)
def f1 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) : Instruction → Bool
  | .constant q =>
    let v0 := IntervalDyadic.ofIntervalRat (IntervalRat.singleton 0) evaluationConfig.precision
    same v0 (G i 1)
  | .copy a =>
    let v0 := G a 1
    same v0 (G i 1)
  | .add a b =>
    let v0 := G a 1
    let v1 := G b 1
    let v2 := (IntervalDyadic.add v0 v1).roundOut evaluationConfig.precision
    same v2 (G i 1)
  | .mul a b =>
    let v0 := G a 1
    let v1 := G b 0
    let v2 := (IntervalDyadic.mul v0 v1).roundOut evaluationConfig.precision
    let v3 := G a 0
    let v4 := G b 1
    let v5 := (IntervalDyadic.mul v3 v4).roundOut evaluationConfig.precision
    let v6 := (IntervalDyadic.add v2 v5).roundOut evaluationConfig.precision
    same v6 (G i 1)
  | .neg a =>
    let v0 := G a 1
    let v1 := IntervalDyadic.neg v0
    same v1 (G i 1)
  | .inv a =>
    let v0 := some (G a 1)
    let v1 := some (G a 0)
    let v2 := optinv v1
    let v3 := optmul v2 v2
    let v4 := optmul v0 v3
    let v5 := optneg v4
    optSame v5 (G i 1)
  | .sin a =>
    let v0 := G a 0
    let v1 := cosEndpointsDyadic v0 evaluationConfig
    let v2 := G a 1
    let v3 := (IntervalDyadic.mul v1 v2).roundOut evaluationConfig.precision
    same v3 (G i 1)
  | .cos a =>
    let v0 := G a 0
    let v1 := sinEndpointsDyadic v0 evaluationConfig
    let v2 := IntervalDyadic.neg v1
    let v3 := G a 1
    let v4 := (IntervalDyadic.mul v2 v3).roundOut evaluationConfig.precision
    same v4 (G i 1)
  | .log a =>
    let v0 := some (G a 1)
    let v1 := some (G a 0)
    let v2 := optinv v1
    let v3 := optmul v0 v2
    optSame v3 (G i 1)
def f2 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) : Instruction → Bool
  | .constant q =>
    let v0 := IntervalDyadic.ofIntervalRat (IntervalRat.singleton 0) evaluationConfig.precision
    same v0 (G i 2)
  | .copy a =>
    let v0 := G a 2
    same v0 (G i 2)
  | .add a b =>
    let v0 := G a 2
    let v1 := G b 2
    let v2 := (IntervalDyadic.add v0 v1).roundOut evaluationConfig.precision
    same v2 (G i 2)
  | .mul a b =>
    let v0 := G a 2
    let v1 := G b 0
    let v2 := (IntervalDyadic.mul v0 v1).roundOut evaluationConfig.precision
    let v3 := G a 0
    let v4 := G b 2
    let v5 := (IntervalDyadic.mul v3 v4).roundOut evaluationConfig.precision
    let v6 := (IntervalDyadic.add v2 v5).roundOut evaluationConfig.precision
    same v6 (G i 2)
  | .neg a =>
    let v0 := G a 2
    let v1 := IntervalDyadic.neg v0
    same v1 (G i 2)
  | .inv a =>
    let v0 := some (G a 2)
    let v1 := some (G a 0)
    let v2 := optinv v1
    let v3 := optmul v2 v2
    let v4 := optmul v0 v3
    let v5 := optneg v4
    optSame v5 (G i 2)
  | .sin a =>
    let v0 := G a 0
    let v1 := cosEndpointsDyadic v0 evaluationConfig
    let v2 := G a 2
    let v3 := (IntervalDyadic.mul v1 v2).roundOut evaluationConfig.precision
    same v3 (G i 2)
  | .cos a =>
    let v0 := G a 0
    let v1 := sinEndpointsDyadic v0 evaluationConfig
    let v2 := IntervalDyadic.neg v1
    let v3 := G a 2
    let v4 := (IntervalDyadic.mul v2 v3).roundOut evaluationConfig.precision
    same v4 (G i 2)
  | .log a =>
    let v0 := some (G a 2)
    let v1 := some (G a 0)
    let v2 := optinv v1
    let v3 := optmul v0 v2
    optSame v3 (G i 2)
def f3 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) : Instruction → Bool
  | .constant q =>
    let v0 := IntervalDyadic.ofIntervalRat (IntervalRat.singleton 0) evaluationConfig.precision
    same v0 (G i 3)
  | .copy a =>
    let v0 := G a 3
    same v0 (G i 3)
  | .add a b =>
    let v0 := G a 3
    let v1 := G b 3
    let v2 := (IntervalDyadic.add v0 v1).roundOut evaluationConfig.precision
    same v2 (G i 3)
  | .mul a b =>
    let v0 := G a 3
    let v1 := G b 0
    let v2 := (IntervalDyadic.mul v0 v1).roundOut evaluationConfig.precision
    let v3 := G a 0
    let v4 := G b 3
    let v5 := (IntervalDyadic.mul v3 v4).roundOut evaluationConfig.precision
    let v6 := (IntervalDyadic.add v2 v5).roundOut evaluationConfig.precision
    same v6 (G i 3)
  | .neg a =>
    let v0 := G a 3
    let v1 := IntervalDyadic.neg v0
    same v1 (G i 3)
  | .inv a =>
    let v0 := some (G a 3)
    let v1 := some (G a 0)
    let v2 := optinv v1
    let v3 := optmul v2 v2
    let v4 := optmul v0 v3
    let v5 := optneg v4
    optSame v5 (G i 3)
  | .sin a =>
    let v0 := G a 0
    let v1 := cosEndpointsDyadic v0 evaluationConfig
    let v2 := G a 3
    let v3 := (IntervalDyadic.mul v1 v2).roundOut evaluationConfig.precision
    same v3 (G i 3)
  | .cos a =>
    let v0 := G a 0
    let v1 := sinEndpointsDyadic v0 evaluationConfig
    let v2 := IntervalDyadic.neg v1
    let v3 := G a 3
    let v4 := (IntervalDyadic.mul v2 v3).roundOut evaluationConfig.precision
    same v4 (G i 3)
  | .log a =>
    let v0 := some (G a 3)
    let v1 := some (G a 0)
    let v2 := optinv v1
    let v3 := optmul v0 v2
    optSame v3 (G i 3)
def f4 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) : Instruction → Bool
  | .constant q =>
    let v0 := IntervalDyadic.ofIntervalRat (IntervalRat.singleton 0) evaluationConfig.precision
    same v0 (G i 4)
  | .copy a =>
    let v0 := G a 4
    same v0 (G i 4)
  | .add a b =>
    let v0 := G a 4
    let v1 := G b 4
    let v2 := (IntervalDyadic.add v0 v1).roundOut evaluationConfig.precision
    same v2 (G i 4)
  | .mul a b =>
    let v0 := G a 4
    let v1 := G b 0
    let v2 := (IntervalDyadic.mul v0 v1).roundOut evaluationConfig.precision
    let v3 := G a 1
    let v4 := G b 1
    let v5 := (IntervalDyadic.mul v3 v4).roundOut evaluationConfig.precision
    let v6 := (IntervalDyadic.add v2 v5).roundOut evaluationConfig.precision
    let v7 := G a 1
    let v8 := G b 1
    let v9 := (IntervalDyadic.mul v7 v8).roundOut evaluationConfig.precision
    let v10 := G a 0
    let v11 := G b 4
    let v12 := (IntervalDyadic.mul v10 v11).roundOut evaluationConfig.precision
    let v13 := (IntervalDyadic.add v9 v12).roundOut evaluationConfig.precision
    let v14 := (IntervalDyadic.add v6 v13).roundOut evaluationConfig.precision
    same v14 (G i 4)
  | .neg a =>
    let v0 := G a 4
    let v1 := IntervalDyadic.neg v0
    same v1 (G i 4)
  | .inv a =>
    let v0 := some (G a 4)
    let v1 := some (G a 0)
    let v2 := optinv v1
    let v3 := optmul v2 v2
    let v4 := optmul v0 v3
    let v5 := some (G a 1)
    let v6 := some (G a 1)
    let v7 := optmul v6 v3
    let v8 := optneg v7
    let v9 := optmul v8 v2
    let v10 := optmul v2 v8
    let v11 := optadd v9 v10
    let v12 := optmul v5 v11
    let v13 := optadd v4 v12
    let v14 := optneg v13
    optSame v14 (G i 4)
  | .sin a =>
    let v0 := G a 0
    let v1 := sinEndpointsDyadic v0 evaluationConfig
    let v2 := IntervalDyadic.neg v1
    let v3 := G a 1
    let v4 := (IntervalDyadic.mul v2 v3).roundOut evaluationConfig.precision
    let v5 := G a 1
    let v6 := (IntervalDyadic.mul v4 v5).roundOut evaluationConfig.precision
    let v7 := cosEndpointsDyadic v0 evaluationConfig
    let v8 := G a 4
    let v9 := (IntervalDyadic.mul v7 v8).roundOut evaluationConfig.precision
    let v10 := (IntervalDyadic.add v6 v9).roundOut evaluationConfig.precision
    same v10 (G i 4)
  | .cos a =>
    let v0 := G a 0
    let v1 := cosEndpointsDyadic v0 evaluationConfig
    let v2 := G a 1
    let v3 := (IntervalDyadic.mul v1 v2).roundOut evaluationConfig.precision
    let v4 := IntervalDyadic.neg v3
    let v5 := G a 1
    let v6 := (IntervalDyadic.mul v4 v5).roundOut evaluationConfig.precision
    let v7 := sinEndpointsDyadic v0 evaluationConfig
    let v8 := IntervalDyadic.neg v7
    let v9 := G a 4
    let v10 := (IntervalDyadic.mul v8 v9).roundOut evaluationConfig.precision
    let v11 := (IntervalDyadic.add v6 v10).roundOut evaluationConfig.precision
    same v11 (G i 4)
  | .log a =>
    let v0 := some (G a 4)
    let v1 := some (G a 0)
    let v2 := optinv v1
    let v3 := optmul v0 v2
    let v4 := some (G a 1)
    let v5 := some (G a 1)
    let v6 := optmul v2 v2
    let v7 := optmul v5 v6
    let v8 := optneg v7
    let v9 := optmul v4 v8
    let v10 := optadd v3 v9
    optSame v10 (G i 4)
def f5 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) : Instruction → Bool
  | .constant q =>
    let v0 := IntervalDyadic.ofIntervalRat (IntervalRat.singleton 0) evaluationConfig.precision
    same v0 (G i 5)
  | .copy a =>
    let v0 := G a 5
    same v0 (G i 5)
  | .add a b =>
    let v0 := G a 5
    let v1 := G b 5
    let v2 := (IntervalDyadic.add v0 v1).roundOut evaluationConfig.precision
    same v2 (G i 5)
  | .mul a b =>
    let v0 := G a 5
    let v1 := G b 0
    let v2 := (IntervalDyadic.mul v0 v1).roundOut evaluationConfig.precision
    let v3 := G a 1
    let v4 := G b 2
    let v5 := (IntervalDyadic.mul v3 v4).roundOut evaluationConfig.precision
    let v6 := (IntervalDyadic.add v2 v5).roundOut evaluationConfig.precision
    let v7 := G a 2
    let v8 := G b 1
    let v9 := (IntervalDyadic.mul v7 v8).roundOut evaluationConfig.precision
    let v10 := G a 0
    let v11 := G b 5
    let v12 := (IntervalDyadic.mul v10 v11).roundOut evaluationConfig.precision
    let v13 := (IntervalDyadic.add v9 v12).roundOut evaluationConfig.precision
    let v14 := (IntervalDyadic.add v6 v13).roundOut evaluationConfig.precision
    same v14 (G i 5)
  | .neg a =>
    let v0 := G a 5
    let v1 := IntervalDyadic.neg v0
    same v1 (G i 5)
  | .inv a =>
    let v0 := some (G a 5)
    let v1 := some (G a 0)
    let v2 := optinv v1
    let v3 := optmul v2 v2
    let v4 := optmul v0 v3
    let v5 := some (G a 1)
    let v6 := some (G a 2)
    let v7 := optmul v6 v3
    let v8 := optneg v7
    let v9 := optmul v8 v2
    let v10 := optmul v2 v8
    let v11 := optadd v9 v10
    let v12 := optmul v5 v11
    let v13 := optadd v4 v12
    let v14 := optneg v13
    optSame v14 (G i 5)
  | .sin a =>
    let v0 := G a 0
    let v1 := sinEndpointsDyadic v0 evaluationConfig
    let v2 := IntervalDyadic.neg v1
    let v3 := G a 2
    let v4 := (IntervalDyadic.mul v2 v3).roundOut evaluationConfig.precision
    let v5 := G a 1
    let v6 := (IntervalDyadic.mul v4 v5).roundOut evaluationConfig.precision
    let v7 := cosEndpointsDyadic v0 evaluationConfig
    let v8 := G a 5
    let v9 := (IntervalDyadic.mul v7 v8).roundOut evaluationConfig.precision
    let v10 := (IntervalDyadic.add v6 v9).roundOut evaluationConfig.precision
    same v10 (G i 5)
  | .cos a =>
    let v0 := G a 0
    let v1 := cosEndpointsDyadic v0 evaluationConfig
    let v2 := G a 2
    let v3 := (IntervalDyadic.mul v1 v2).roundOut evaluationConfig.precision
    let v4 := IntervalDyadic.neg v3
    let v5 := G a 1
    let v6 := (IntervalDyadic.mul v4 v5).roundOut evaluationConfig.precision
    let v7 := sinEndpointsDyadic v0 evaluationConfig
    let v8 := IntervalDyadic.neg v7
    let v9 := G a 5
    let v10 := (IntervalDyadic.mul v8 v9).roundOut evaluationConfig.precision
    let v11 := (IntervalDyadic.add v6 v10).roundOut evaluationConfig.precision
    same v11 (G i 5)
  | .log a =>
    let v0 := some (G a 5)
    let v1 := some (G a 0)
    let v2 := optinv v1
    let v3 := optmul v0 v2
    let v4 := some (G a 1)
    let v5 := some (G a 2)
    let v6 := optmul v2 v2
    let v7 := optmul v5 v6
    let v8 := optneg v7
    let v9 := optmul v4 v8
    let v10 := optadd v3 v9
    optSame v10 (G i 5)
def f6 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) : Instruction → Bool
  | .constant q =>
    let v0 := IntervalDyadic.ofIntervalRat (IntervalRat.singleton 0) evaluationConfig.precision
    same v0 (G i 6)
  | .copy a =>
    let v0 := G a 6
    same v0 (G i 6)
  | .add a b =>
    let v0 := G a 6
    let v1 := G b 6
    let v2 := (IntervalDyadic.add v0 v1).roundOut evaluationConfig.precision
    same v2 (G i 6)
  | .mul a b =>
    let v0 := G a 6
    let v1 := G b 0
    let v2 := (IntervalDyadic.mul v0 v1).roundOut evaluationConfig.precision
    let v3 := G a 1
    let v4 := G b 3
    let v5 := (IntervalDyadic.mul v3 v4).roundOut evaluationConfig.precision
    let v6 := (IntervalDyadic.add v2 v5).roundOut evaluationConfig.precision
    let v7 := G a 3
    let v8 := G b 1
    let v9 := (IntervalDyadic.mul v7 v8).roundOut evaluationConfig.precision
    let v10 := G a 0
    let v11 := G b 6
    let v12 := (IntervalDyadic.mul v10 v11).roundOut evaluationConfig.precision
    let v13 := (IntervalDyadic.add v9 v12).roundOut evaluationConfig.precision
    let v14 := (IntervalDyadic.add v6 v13).roundOut evaluationConfig.precision
    same v14 (G i 6)
  | .neg a =>
    let v0 := G a 6
    let v1 := IntervalDyadic.neg v0
    same v1 (G i 6)
  | .inv a =>
    let v0 := some (G a 6)
    let v1 := some (G a 0)
    let v2 := optinv v1
    let v3 := optmul v2 v2
    let v4 := optmul v0 v3
    let v5 := some (G a 1)
    let v6 := some (G a 3)
    let v7 := optmul v6 v3
    let v8 := optneg v7
    let v9 := optmul v8 v2
    let v10 := optmul v2 v8
    let v11 := optadd v9 v10
    let v12 := optmul v5 v11
    let v13 := optadd v4 v12
    let v14 := optneg v13
    optSame v14 (G i 6)
  | .sin a =>
    let v0 := G a 0
    let v1 := sinEndpointsDyadic v0 evaluationConfig
    let v2 := IntervalDyadic.neg v1
    let v3 := G a 3
    let v4 := (IntervalDyadic.mul v2 v3).roundOut evaluationConfig.precision
    let v5 := G a 1
    let v6 := (IntervalDyadic.mul v4 v5).roundOut evaluationConfig.precision
    let v7 := cosEndpointsDyadic v0 evaluationConfig
    let v8 := G a 6
    let v9 := (IntervalDyadic.mul v7 v8).roundOut evaluationConfig.precision
    let v10 := (IntervalDyadic.add v6 v9).roundOut evaluationConfig.precision
    same v10 (G i 6)
  | .cos a =>
    let v0 := G a 0
    let v1 := cosEndpointsDyadic v0 evaluationConfig
    let v2 := G a 3
    let v3 := (IntervalDyadic.mul v1 v2).roundOut evaluationConfig.precision
    let v4 := IntervalDyadic.neg v3
    let v5 := G a 1
    let v6 := (IntervalDyadic.mul v4 v5).roundOut evaluationConfig.precision
    let v7 := sinEndpointsDyadic v0 evaluationConfig
    let v8 := IntervalDyadic.neg v7
    let v9 := G a 6
    let v10 := (IntervalDyadic.mul v8 v9).roundOut evaluationConfig.precision
    let v11 := (IntervalDyadic.add v6 v10).roundOut evaluationConfig.precision
    same v11 (G i 6)
  | .log a =>
    let v0 := some (G a 6)
    let v1 := some (G a 0)
    let v2 := optinv v1
    let v3 := optmul v0 v2
    let v4 := some (G a 1)
    let v5 := some (G a 3)
    let v6 := optmul v2 v2
    let v7 := optmul v5 v6
    let v8 := optneg v7
    let v9 := optmul v4 v8
    let v10 := optadd v3 v9
    optSame v10 (G i 6)
def f7 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) : Instruction → Bool
  | .constant q =>
    let v0 := IntervalDyadic.ofIntervalRat (IntervalRat.singleton 0) evaluationConfig.precision
    same v0 (G i 7)
  | .copy a =>
    let v0 := G a 7
    same v0 (G i 7)
  | .add a b =>
    let v0 := G a 7
    let v1 := G b 7
    let v2 := (IntervalDyadic.add v0 v1).roundOut evaluationConfig.precision
    same v2 (G i 7)
  | .mul a b =>
    let v0 := G a 7
    let v1 := G b 0
    let v2 := (IntervalDyadic.mul v0 v1).roundOut evaluationConfig.precision
    let v3 := G a 2
    let v4 := G b 2
    let v5 := (IntervalDyadic.mul v3 v4).roundOut evaluationConfig.precision
    let v6 := (IntervalDyadic.add v2 v5).roundOut evaluationConfig.precision
    let v7 := G a 2
    let v8 := G b 2
    let v9 := (IntervalDyadic.mul v7 v8).roundOut evaluationConfig.precision
    let v10 := G a 0
    let v11 := G b 7
    let v12 := (IntervalDyadic.mul v10 v11).roundOut evaluationConfig.precision
    let v13 := (IntervalDyadic.add v9 v12).roundOut evaluationConfig.precision
    let v14 := (IntervalDyadic.add v6 v13).roundOut evaluationConfig.precision
    same v14 (G i 7)
  | .neg a =>
    let v0 := G a 7
    let v1 := IntervalDyadic.neg v0
    same v1 (G i 7)
  | .inv a =>
    let v0 := some (G a 7)
    let v1 := some (G a 0)
    let v2 := optinv v1
    let v3 := optmul v2 v2
    let v4 := optmul v0 v3
    let v5 := some (G a 2)
    let v6 := some (G a 2)
    let v7 := optmul v6 v3
    let v8 := optneg v7
    let v9 := optmul v8 v2
    let v10 := optmul v2 v8
    let v11 := optadd v9 v10
    let v12 := optmul v5 v11
    let v13 := optadd v4 v12
    let v14 := optneg v13
    optSame v14 (G i 7)
  | .sin a =>
    let v0 := G a 0
    let v1 := sinEndpointsDyadic v0 evaluationConfig
    let v2 := IntervalDyadic.neg v1
    let v3 := G a 2
    let v4 := (IntervalDyadic.mul v2 v3).roundOut evaluationConfig.precision
    let v5 := G a 2
    let v6 := (IntervalDyadic.mul v4 v5).roundOut evaluationConfig.precision
    let v7 := cosEndpointsDyadic v0 evaluationConfig
    let v8 := G a 7
    let v9 := (IntervalDyadic.mul v7 v8).roundOut evaluationConfig.precision
    let v10 := (IntervalDyadic.add v6 v9).roundOut evaluationConfig.precision
    same v10 (G i 7)
  | .cos a =>
    let v0 := G a 0
    let v1 := cosEndpointsDyadic v0 evaluationConfig
    let v2 := G a 2
    let v3 := (IntervalDyadic.mul v1 v2).roundOut evaluationConfig.precision
    let v4 := IntervalDyadic.neg v3
    let v5 := G a 2
    let v6 := (IntervalDyadic.mul v4 v5).roundOut evaluationConfig.precision
    let v7 := sinEndpointsDyadic v0 evaluationConfig
    let v8 := IntervalDyadic.neg v7
    let v9 := G a 7
    let v10 := (IntervalDyadic.mul v8 v9).roundOut evaluationConfig.precision
    let v11 := (IntervalDyadic.add v6 v10).roundOut evaluationConfig.precision
    same v11 (G i 7)
  | .log a =>
    let v0 := some (G a 7)
    let v1 := some (G a 0)
    let v2 := optinv v1
    let v3 := optmul v0 v2
    let v4 := some (G a 2)
    let v5 := some (G a 2)
    let v6 := optmul v2 v2
    let v7 := optmul v5 v6
    let v8 := optneg v7
    let v9 := optmul v4 v8
    let v10 := optadd v3 v9
    optSame v10 (G i 7)
def f8 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) : Instruction → Bool
  | .constant q =>
    let v0 := IntervalDyadic.ofIntervalRat (IntervalRat.singleton 0) evaluationConfig.precision
    same v0 (G i 8)
  | .copy a =>
    let v0 := G a 8
    same v0 (G i 8)
  | .add a b =>
    let v0 := G a 8
    let v1 := G b 8
    let v2 := (IntervalDyadic.add v0 v1).roundOut evaluationConfig.precision
    same v2 (G i 8)
  | .mul a b =>
    let v0 := G a 8
    let v1 := G b 0
    let v2 := (IntervalDyadic.mul v0 v1).roundOut evaluationConfig.precision
    let v3 := G a 2
    let v4 := G b 3
    let v5 := (IntervalDyadic.mul v3 v4).roundOut evaluationConfig.precision
    let v6 := (IntervalDyadic.add v2 v5).roundOut evaluationConfig.precision
    let v7 := G a 3
    let v8 := G b 2
    let v9 := (IntervalDyadic.mul v7 v8).roundOut evaluationConfig.precision
    let v10 := G a 0
    let v11 := G b 8
    let v12 := (IntervalDyadic.mul v10 v11).roundOut evaluationConfig.precision
    let v13 := (IntervalDyadic.add v9 v12).roundOut evaluationConfig.precision
    let v14 := (IntervalDyadic.add v6 v13).roundOut evaluationConfig.precision
    same v14 (G i 8)
  | .neg a =>
    let v0 := G a 8
    let v1 := IntervalDyadic.neg v0
    same v1 (G i 8)
  | .inv a =>
    let v0 := some (G a 8)
    let v1 := some (G a 0)
    let v2 := optinv v1
    let v3 := optmul v2 v2
    let v4 := optmul v0 v3
    let v5 := some (G a 2)
    let v6 := some (G a 3)
    let v7 := optmul v6 v3
    let v8 := optneg v7
    let v9 := optmul v8 v2
    let v10 := optmul v2 v8
    let v11 := optadd v9 v10
    let v12 := optmul v5 v11
    let v13 := optadd v4 v12
    let v14 := optneg v13
    optSame v14 (G i 8)
  | .sin a =>
    let v0 := G a 0
    let v1 := sinEndpointsDyadic v0 evaluationConfig
    let v2 := IntervalDyadic.neg v1
    let v3 := G a 3
    let v4 := (IntervalDyadic.mul v2 v3).roundOut evaluationConfig.precision
    let v5 := G a 2
    let v6 := (IntervalDyadic.mul v4 v5).roundOut evaluationConfig.precision
    let v7 := cosEndpointsDyadic v0 evaluationConfig
    let v8 := G a 8
    let v9 := (IntervalDyadic.mul v7 v8).roundOut evaluationConfig.precision
    let v10 := (IntervalDyadic.add v6 v9).roundOut evaluationConfig.precision
    same v10 (G i 8)
  | .cos a =>
    let v0 := G a 0
    let v1 := cosEndpointsDyadic v0 evaluationConfig
    let v2 := G a 3
    let v3 := (IntervalDyadic.mul v1 v2).roundOut evaluationConfig.precision
    let v4 := IntervalDyadic.neg v3
    let v5 := G a 2
    let v6 := (IntervalDyadic.mul v4 v5).roundOut evaluationConfig.precision
    let v7 := sinEndpointsDyadic v0 evaluationConfig
    let v8 := IntervalDyadic.neg v7
    let v9 := G a 8
    let v10 := (IntervalDyadic.mul v8 v9).roundOut evaluationConfig.precision
    let v11 := (IntervalDyadic.add v6 v10).roundOut evaluationConfig.precision
    same v11 (G i 8)
  | .log a =>
    let v0 := some (G a 8)
    let v1 := some (G a 0)
    let v2 := optinv v1
    let v3 := optmul v0 v2
    let v4 := some (G a 2)
    let v5 := some (G a 3)
    let v6 := optmul v2 v2
    let v7 := optmul v5 v6
    let v8 := optneg v7
    let v9 := optmul v4 v8
    let v10 := optadd v3 v9
    optSame v10 (G i 8)
def f9 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) : Instruction → Bool
  | .constant q =>
    let v0 := IntervalDyadic.ofIntervalRat (IntervalRat.singleton 0) evaluationConfig.precision
    same v0 (G i 9)
  | .copy a =>
    let v0 := G a 9
    same v0 (G i 9)
  | .add a b =>
    let v0 := G a 9
    let v1 := G b 9
    let v2 := (IntervalDyadic.add v0 v1).roundOut evaluationConfig.precision
    same v2 (G i 9)
  | .mul a b =>
    let v0 := G a 9
    let v1 := G b 0
    let v2 := (IntervalDyadic.mul v0 v1).roundOut evaluationConfig.precision
    let v3 := G a 3
    let v4 := G b 3
    let v5 := (IntervalDyadic.mul v3 v4).roundOut evaluationConfig.precision
    let v6 := (IntervalDyadic.add v2 v5).roundOut evaluationConfig.precision
    let v7 := G a 3
    let v8 := G b 3
    let v9 := (IntervalDyadic.mul v7 v8).roundOut evaluationConfig.precision
    let v10 := G a 0
    let v11 := G b 9
    let v12 := (IntervalDyadic.mul v10 v11).roundOut evaluationConfig.precision
    let v13 := (IntervalDyadic.add v9 v12).roundOut evaluationConfig.precision
    let v14 := (IntervalDyadic.add v6 v13).roundOut evaluationConfig.precision
    same v14 (G i 9)
  | .neg a =>
    let v0 := G a 9
    let v1 := IntervalDyadic.neg v0
    same v1 (G i 9)
  | .inv a =>
    let v0 := some (G a 9)
    let v1 := some (G a 0)
    let v2 := optinv v1
    let v3 := optmul v2 v2
    let v4 := optmul v0 v3
    let v5 := some (G a 3)
    let v6 := some (G a 3)
    let v7 := optmul v6 v3
    let v8 := optneg v7
    let v9 := optmul v8 v2
    let v10 := optmul v2 v8
    let v11 := optadd v9 v10
    let v12 := optmul v5 v11
    let v13 := optadd v4 v12
    let v14 := optneg v13
    optSame v14 (G i 9)
  | .sin a =>
    let v0 := G a 0
    let v1 := sinEndpointsDyadic v0 evaluationConfig
    let v2 := IntervalDyadic.neg v1
    let v3 := G a 3
    let v4 := (IntervalDyadic.mul v2 v3).roundOut evaluationConfig.precision
    let v5 := G a 3
    let v6 := (IntervalDyadic.mul v4 v5).roundOut evaluationConfig.precision
    let v7 := cosEndpointsDyadic v0 evaluationConfig
    let v8 := G a 9
    let v9 := (IntervalDyadic.mul v7 v8).roundOut evaluationConfig.precision
    let v10 := (IntervalDyadic.add v6 v9).roundOut evaluationConfig.precision
    same v10 (G i 9)
  | .cos a =>
    let v0 := G a 0
    let v1 := cosEndpointsDyadic v0 evaluationConfig
    let v2 := G a 3
    let v3 := (IntervalDyadic.mul v1 v2).roundOut evaluationConfig.precision
    let v4 := IntervalDyadic.neg v3
    let v5 := G a 3
    let v6 := (IntervalDyadic.mul v4 v5).roundOut evaluationConfig.precision
    let v7 := sinEndpointsDyadic v0 evaluationConfig
    let v8 := IntervalDyadic.neg v7
    let v9 := G a 9
    let v10 := (IntervalDyadic.mul v8 v9).roundOut evaluationConfig.precision
    let v11 := (IntervalDyadic.add v6 v10).roundOut evaluationConfig.precision
    same v11 (G i 9)
  | .log a =>
    let v0 := some (G a 9)
    let v1 := some (G a 0)
    let v2 := optinv v1
    let v3 := optmul v0 v2
    let v4 := some (G a 3)
    let v5 := some (G a 3)
    let v6 := optmul v2 v2
    let v7 := optmul v5 v6
    let v8 := optneg v7
    let v9 := optmul v4 v8
    let v10 := optadd v3 v9
    optSame v10 (G i 9)
def allFields (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) (s : Instruction) : Bool :=
  (f0 G i s && (f1 G i s && (f2 G i s && (f3 G i s && (f4 G i s && (f5 G i s && (f6 G i s && (f7 G i s && (f8 G i s && (f9 G i s && true))))))))))
private theorem ok0 {G i s} (h : allFields G i s = true) : f0 G i s = true := by
  simp only [allFields,Bool.and_eq_true] at h
  exact h.1
private theorem ok1 {G i s} (h : allFields G i s = true) : f1 G i s = true := by
  simp only [allFields,Bool.and_eq_true] at h
  exact h.2.1
private theorem ok2 {G i s} (h : allFields G i s = true) : f2 G i s = true := by
  simp only [allFields,Bool.and_eq_true] at h
  exact h.2.2.1
private theorem ok3 {G i s} (h : allFields G i s = true) : f3 G i s = true := by
  simp only [allFields,Bool.and_eq_true] at h
  exact h.2.2.2.1
private theorem ok4 {G i s} (h : allFields G i s = true) : f4 G i s = true := by
  simp only [allFields,Bool.and_eq_true] at h
  exact h.2.2.2.2.1
private theorem ok5 {G i s} (h : allFields G i s = true) : f5 G i s = true := by
  simp only [allFields,Bool.and_eq_true] at h
  exact h.2.2.2.2.2.1
private theorem ok6 {G i s} (h : allFields G i s = true) : f6 G i s = true := by
  simp only [allFields,Bool.and_eq_true] at h
  exact h.2.2.2.2.2.2.1
private theorem ok7 {G i s} (h : allFields G i s = true) : f7 G i s = true := by
  simp only [allFields,Bool.and_eq_true] at h
  exact h.2.2.2.2.2.2.2.1
private theorem ok8 {G i s} (h : allFields G i s = true) : f8 G i s = true := by
  simp only [allFields,Bool.and_eq_true] at h
  exact h.2.2.2.2.2.2.2.2.1
private theorem ok9 {G i s} (h : allFields G i s = true) : f9 G i s = true := by
  simp only [allFields,Bool.and_eq_true] at h
  exact h.2.2.2.2.2.2.2.2.2.1
def view (slots : ℕ → ℕ) (G : ℕ → ℕ → IntervalDyadic) (j : ℕ) := G (j/4) (slots (j%4))
private theorem inSlot0 (slots : ℕ → ℕ) (G : ℕ → ℕ → IntervalDyadic) (r : ℕ) :
    view slots G (2*(2*r)) = G r (slots 0) := by
  simp only [view,show (2*(2*r))/4=r by omega,show (2*(2*r))%4=0 by omega]
private theorem outSlot0 (slots : ℕ → ℕ) (G : ℕ → ℕ → IntervalDyadic) (r : ℕ) :
    view slots G (4*r+0) = G r (slots 0) := by
  simp only [view,show (4*r+0)/4=r by omega,show (4*r+0)%4=0 by omega]
private theorem inSlot1 (slots : ℕ → ℕ) (G : ℕ → ℕ → IntervalDyadic) (r : ℕ) :
    view slots G (2*(2*r)+1) = G r (slots 1) := by
  simp only [view,show (2*(2*r)+1)/4=r by omega,show (2*(2*r)+1)%4=1 by omega]
private theorem outSlot1 (slots : ℕ → ℕ) (G : ℕ → ℕ → IntervalDyadic) (r : ℕ) :
    view slots G (4*r+1) = G r (slots 1) := by
  simp only [view,show (4*r+1)/4=r by omega,show (4*r+1)%4=1 by omega]
private theorem inSlot2 (slots : ℕ → ℕ) (G : ℕ → ℕ → IntervalDyadic) (r : ℕ) :
    view slots G (2*(2*r+1)) = G r (slots 2) := by
  simp only [view,show (2*(2*r+1))/4=r by omega,show (2*(2*r+1))%4=2 by omega]
private theorem outSlot2 (slots : ℕ → ℕ) (G : ℕ → ℕ → IntervalDyadic) (r : ℕ) :
    view slots G (4*r+2) = G r (slots 2) := by
  simp only [view,show (4*r+2)/4=r by omega,show (4*r+2)%4=2 by omega]
private theorem inSlot3 (slots : ℕ → ℕ) (G : ℕ → ℕ → IntervalDyadic) (r : ℕ) :
    view slots G (2*(2*r+1)+1) = G r (slots 3) := by
  simp only [view,show (2*(2*r+1)+1)/4=r by omega,show (2*(2*r+1)+1)%4=3 by omega]
private theorem outSlot3 (slots : ℕ → ℕ) (G : ℕ → ℕ → IntervalDyadic) (r : ℕ) :
    view slots G (4*r+3) = G r (slots 3) := by
  simp only [view,show (4*r+3)/4=r by omega,show (4*r+3)%4=3 by omega]
def slots00 : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 4
  | _ => 0
abbrev view00 := view slots00
private theorem expand00 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) (s : Instruction) :
    register (view00 G) 2 i s = (f0 G i s && (f1 G i s && (f1 G i s && (f4 G i s && true)))) := by
  rw [← full_eq]
  cases s <;> simp only [full,f0,f1,f4,inSlot0,outSlot0,inSlot1,outSlot1,inSlot2,outSlot2,inSlot3,outSlot3,slots00]
theorem project00 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) (s : Instruction)
    (h : allFields G i s = true) : register (view00 G) 2 i s = true := by
  rw [expand00]
  simp only [ok0 h,ok1 h,ok4 h,Bool.true_and]
def slots11 : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | 2 => 2
  | 3 => 7
  | _ => 0
abbrev view11 := view slots11
private theorem expand11 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) (s : Instruction) :
    register (view11 G) 2 i s = (f0 G i s && (f2 G i s && (f2 G i s && (f7 G i s && true)))) := by
  rw [← full_eq]
  cases s <;> simp only [full,f0,f2,f7,inSlot0,outSlot0,inSlot1,outSlot1,inSlot2,outSlot2,inSlot3,outSlot3,slots11]
theorem project11 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) (s : Instruction)
    (h : allFields G i s = true) : register (view11 G) 2 i s = true := by
  rw [expand11]
  simp only [ok0 h,ok2 h,ok7 h,Bool.true_and]
def slots22 : ℕ → ℕ
  | 0 => 0
  | 1 => 3
  | 2 => 3
  | 3 => 9
  | _ => 0
abbrev view22 := view slots22
private theorem expand22 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) (s : Instruction) :
    register (view22 G) 2 i s = (f0 G i s && (f3 G i s && (f3 G i s && (f9 G i s && true)))) := by
  rw [← full_eq]
  cases s <;> simp only [full,f0,f3,f9,inSlot0,outSlot0,inSlot1,outSlot1,inSlot2,outSlot2,inSlot3,outSlot3,slots22]
theorem project22 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) (s : Instruction)
    (h : allFields G i s = true) : register (view22 G) 2 i s = true := by
  rw [expand22]
  simp only [ok0 h,ok3 h,ok9 h,Bool.true_and]
def slots01 : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | 3 => 5
  | _ => 0
abbrev view01 := view slots01
private theorem expand01 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) (s : Instruction) :
    register (view01 G) 2 i s = (f0 G i s && (f2 G i s && (f1 G i s && (f5 G i s && true)))) := by
  rw [← full_eq]
  cases s <;> simp only [full,f0,f1,f2,f5,inSlot0,outSlot0,inSlot1,outSlot1,inSlot2,outSlot2,inSlot3,outSlot3,slots01]
theorem project01 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) (s : Instruction)
    (h : allFields G i s = true) : register (view01 G) 2 i s = true := by
  rw [expand01]
  simp only [ok0 h,ok1 h,ok2 h,ok5 h,Bool.true_and]
def slots02 : ℕ → ℕ
  | 0 => 0
  | 1 => 3
  | 2 => 1
  | 3 => 6
  | _ => 0
abbrev view02 := view slots02
private theorem expand02 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) (s : Instruction) :
    register (view02 G) 2 i s = (f0 G i s && (f3 G i s && (f1 G i s && (f6 G i s && true)))) := by
  rw [← full_eq]
  cases s <;> simp only [full,f0,f1,f3,f6,inSlot0,outSlot0,inSlot1,outSlot1,inSlot2,outSlot2,inSlot3,outSlot3,slots02]
theorem project02 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) (s : Instruction)
    (h : allFields G i s = true) : register (view02 G) 2 i s = true := by
  rw [expand02]
  simp only [ok0 h,ok1 h,ok3 h,ok6 h,Bool.true_and]
def slots12 : ℕ → ℕ
  | 0 => 0
  | 1 => 3
  | 2 => 2
  | 3 => 8
  | _ => 0
abbrev view12 := view slots12
private theorem expand12 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) (s : Instruction) :
    register (view12 G) 2 i s = (f0 G i s && (f3 G i s && (f2 G i s && (f8 G i s && true)))) := by
  rw [← full_eq]
  cases s <;> simp only [full,f0,f2,f3,f8,inSlot0,outSlot0,inSlot1,outSlot1,inSlot2,outSlot2,inSlot3,outSlot3,slots12]
theorem project12 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) (s : Instruction)
    (h : allFields G i s = true) : register (view12 G) 2 i s = true := by
  rw [expand12]
  simp only [ok0 h,ok2 h,ok3 h,ok8 h,Bool.true_and]
end SectorJet.Fields2

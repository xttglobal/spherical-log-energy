/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import JetRange
open Smale7 Smale7.C07 LeanCert.Core LeanCert.Engine SectorJet

set_option maxHeartbeats 0
set_option maxRecDepth 32768

namespace SectorJet.Fields3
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
    (same v0 (W (8*i+0)) && (same v1 (W (8*i+1)) && (same v1 (W (8*i+2)) && (same v1 (W (8*i+3)) && (same v1 (W (8*i+4)) && (same v1 (W (8*i+5)) && (same v1 (W (8*i+6)) && (same v1 (W (8*i+7)) && true))))))))
  | .copy a =>
    let v0 := W (2*(2*(2*a)))
    let v1 := W (2*(2*(2*a))+1)
    let v2 := W (2*(2*(2*a)+1))
    let v3 := W (2*(2*(2*a)+1)+1)
    let v4 := W (2*(2*(2*a+1)))
    let v5 := W (2*(2*(2*a+1))+1)
    let v6 := W (2*(2*(2*a+1)+1))
    let v7 := W (2*(2*(2*a+1)+1)+1)
    (same v0 (W (8*i+0)) && (same v1 (W (8*i+1)) && (same v2 (W (8*i+2)) && (same v3 (W (8*i+3)) && (same v4 (W (8*i+4)) && (same v5 (W (8*i+5)) && (same v6 (W (8*i+6)) && (same v7 (W (8*i+7)) && true))))))))
  | .add a b =>
    let v0 := W (2*(2*(2*a)))
    let v1 := W (2*(2*(2*b)))
    let v2 := (IntervalDyadic.add v0 v1).roundOut evaluationConfig.precision
    let v3 := W (2*(2*(2*a))+1)
    let v4 := W (2*(2*(2*b))+1)
    let v5 := (IntervalDyadic.add v3 v4).roundOut evaluationConfig.precision
    let v6 := W (2*(2*(2*a)+1))
    let v7 := W (2*(2*(2*b)+1))
    let v8 := (IntervalDyadic.add v6 v7).roundOut evaluationConfig.precision
    let v9 := W (2*(2*(2*a)+1)+1)
    let v10 := W (2*(2*(2*b)+1)+1)
    let v11 := (IntervalDyadic.add v9 v10).roundOut evaluationConfig.precision
    let v12 := W (2*(2*(2*a+1)))
    let v13 := W (2*(2*(2*b+1)))
    let v14 := (IntervalDyadic.add v12 v13).roundOut evaluationConfig.precision
    let v15 := W (2*(2*(2*a+1))+1)
    let v16 := W (2*(2*(2*b+1))+1)
    let v17 := (IntervalDyadic.add v15 v16).roundOut evaluationConfig.precision
    let v18 := W (2*(2*(2*a+1)+1))
    let v19 := W (2*(2*(2*b+1)+1))
    let v20 := (IntervalDyadic.add v18 v19).roundOut evaluationConfig.precision
    let v21 := W (2*(2*(2*a+1)+1)+1)
    let v22 := W (2*(2*(2*b+1)+1)+1)
    let v23 := (IntervalDyadic.add v21 v22).roundOut evaluationConfig.precision
    (same v2 (W (8*i+0)) && (same v5 (W (8*i+1)) && (same v8 (W (8*i+2)) && (same v11 (W (8*i+3)) && (same v14 (W (8*i+4)) && (same v17 (W (8*i+5)) && (same v20 (W (8*i+6)) && (same v23 (W (8*i+7)) && true))))))))
  | .mul a b =>
    let v0 := W (2*(2*(2*a)))
    let v1 := W (2*(2*(2*b)))
    let v2 := (IntervalDyadic.mul v0 v1).roundOut evaluationConfig.precision
    let v3 := W (2*(2*(2*a))+1)
    let v4 := (IntervalDyadic.mul v3 v1).roundOut evaluationConfig.precision
    let v5 := W (2*(2*(2*b))+1)
    let v6 := (IntervalDyadic.mul v0 v5).roundOut evaluationConfig.precision
    let v7 := (IntervalDyadic.add v4 v6).roundOut evaluationConfig.precision
    let v8 := W (2*(2*(2*a)+1))
    let v9 := (IntervalDyadic.mul v8 v1).roundOut evaluationConfig.precision
    let v10 := W (2*(2*(2*b)+1))
    let v11 := (IntervalDyadic.mul v0 v10).roundOut evaluationConfig.precision
    let v12 := (IntervalDyadic.add v9 v11).roundOut evaluationConfig.precision
    let v13 := W (2*(2*(2*a)+1)+1)
    let v14 := (IntervalDyadic.mul v13 v1).roundOut evaluationConfig.precision
    let v15 := (IntervalDyadic.mul v8 v5).roundOut evaluationConfig.precision
    let v16 := (IntervalDyadic.add v14 v15).roundOut evaluationConfig.precision
    let v17 := (IntervalDyadic.mul v3 v10).roundOut evaluationConfig.precision
    let v18 := W (2*(2*(2*b)+1)+1)
    let v19 := (IntervalDyadic.mul v0 v18).roundOut evaluationConfig.precision
    let v20 := (IntervalDyadic.add v17 v19).roundOut evaluationConfig.precision
    let v21 := (IntervalDyadic.add v16 v20).roundOut evaluationConfig.precision
    let v22 := W (2*(2*(2*a+1)))
    let v23 := (IntervalDyadic.mul v22 v1).roundOut evaluationConfig.precision
    let v24 := W (2*(2*(2*b+1)))
    let v25 := (IntervalDyadic.mul v0 v24).roundOut evaluationConfig.precision
    let v26 := (IntervalDyadic.add v23 v25).roundOut evaluationConfig.precision
    let v27 := W (2*(2*(2*a+1))+1)
    let v28 := (IntervalDyadic.mul v27 v1).roundOut evaluationConfig.precision
    let v29 := (IntervalDyadic.mul v22 v5).roundOut evaluationConfig.precision
    let v30 := (IntervalDyadic.add v28 v29).roundOut evaluationConfig.precision
    let v31 := (IntervalDyadic.mul v3 v24).roundOut evaluationConfig.precision
    let v32 := W (2*(2*(2*b+1))+1)
    let v33 := (IntervalDyadic.mul v0 v32).roundOut evaluationConfig.precision
    let v34 := (IntervalDyadic.add v31 v33).roundOut evaluationConfig.precision
    let v35 := (IntervalDyadic.add v30 v34).roundOut evaluationConfig.precision
    let v36 := W (2*(2*(2*a+1)+1))
    let v37 := (IntervalDyadic.mul v36 v1).roundOut evaluationConfig.precision
    let v38 := (IntervalDyadic.mul v22 v10).roundOut evaluationConfig.precision
    let v39 := (IntervalDyadic.add v37 v38).roundOut evaluationConfig.precision
    let v40 := (IntervalDyadic.mul v8 v24).roundOut evaluationConfig.precision
    let v41 := W (2*(2*(2*b+1)+1))
    let v42 := (IntervalDyadic.mul v0 v41).roundOut evaluationConfig.precision
    let v43 := (IntervalDyadic.add v40 v42).roundOut evaluationConfig.precision
    let v44 := (IntervalDyadic.add v39 v43).roundOut evaluationConfig.precision
    let v45 := W (2*(2*(2*a+1)+1)+1)
    let v46 := (IntervalDyadic.mul v45 v1).roundOut evaluationConfig.precision
    let v47 := (IntervalDyadic.mul v36 v5).roundOut evaluationConfig.precision
    let v48 := (IntervalDyadic.add v46 v47).roundOut evaluationConfig.precision
    let v49 := (IntervalDyadic.mul v27 v10).roundOut evaluationConfig.precision
    let v50 := (IntervalDyadic.mul v22 v18).roundOut evaluationConfig.precision
    let v51 := (IntervalDyadic.add v49 v50).roundOut evaluationConfig.precision
    let v52 := (IntervalDyadic.add v48 v51).roundOut evaluationConfig.precision
    let v53 := (IntervalDyadic.mul v13 v24).roundOut evaluationConfig.precision
    let v54 := (IntervalDyadic.mul v8 v32).roundOut evaluationConfig.precision
    let v55 := (IntervalDyadic.add v53 v54).roundOut evaluationConfig.precision
    let v56 := (IntervalDyadic.mul v3 v41).roundOut evaluationConfig.precision
    let v57 := W (2*(2*(2*b+1)+1)+1)
    let v58 := (IntervalDyadic.mul v0 v57).roundOut evaluationConfig.precision
    let v59 := (IntervalDyadic.add v56 v58).roundOut evaluationConfig.precision
    let v60 := (IntervalDyadic.add v55 v59).roundOut evaluationConfig.precision
    let v61 := (IntervalDyadic.add v52 v60).roundOut evaluationConfig.precision
    (same v2 (W (8*i+0)) && (same v7 (W (8*i+1)) && (same v12 (W (8*i+2)) && (same v21 (W (8*i+3)) && (same v26 (W (8*i+4)) && (same v35 (W (8*i+5)) && (same v44 (W (8*i+6)) && (same v61 (W (8*i+7)) && true))))))))
  | .neg a =>
    let v0 := W (2*(2*(2*a)))
    let v1 := IntervalDyadic.neg v0
    let v2 := W (2*(2*(2*a))+1)
    let v3 := IntervalDyadic.neg v2
    let v4 := W (2*(2*(2*a)+1))
    let v5 := IntervalDyadic.neg v4
    let v6 := W (2*(2*(2*a)+1)+1)
    let v7 := IntervalDyadic.neg v6
    let v8 := W (2*(2*(2*a+1)))
    let v9 := IntervalDyadic.neg v8
    let v10 := W (2*(2*(2*a+1))+1)
    let v11 := IntervalDyadic.neg v10
    let v12 := W (2*(2*(2*a+1)+1))
    let v13 := IntervalDyadic.neg v12
    let v14 := W (2*(2*(2*a+1)+1)+1)
    let v15 := IntervalDyadic.neg v14
    (same v1 (W (8*i+0)) && (same v3 (W (8*i+1)) && (same v5 (W (8*i+2)) && (same v7 (W (8*i+3)) && (same v9 (W (8*i+4)) && (same v11 (W (8*i+5)) && (same v13 (W (8*i+6)) && (same v15 (W (8*i+7)) && true))))))))
  | .inv a =>
    let v0 := some (W (2*(2*(2*a))))
    let v1 := optinv v0
    let v2 := some (W (2*(2*(2*a))+1))
    let v3 := optmul v1 v1
    let v4 := optmul v2 v3
    let v5 := optneg v4
    let v6 := some (W (2*(2*(2*a)+1)))
    let v7 := optmul v6 v3
    let v8 := optneg v7
    let v9 := some (W (2*(2*(2*a)+1)+1))
    let v10 := optmul v9 v3
    let v11 := optmul v5 v1
    let v12 := optmul v1 v5
    let v13 := optadd v11 v12
    let v14 := optmul v6 v13
    let v15 := optadd v10 v14
    let v16 := optneg v15
    let v17 := some (W (2*(2*(2*a+1))))
    let v18 := optmul v17 v3
    let v19 := optneg v18
    let v20 := some (W (2*(2*(2*a+1))+1))
    let v21 := optmul v20 v3
    let v22 := optmul v17 v13
    let v23 := optadd v21 v22
    let v24 := optneg v23
    let v25 := some (W (2*(2*(2*a+1)+1)))
    let v26 := optmul v25 v3
    let v27 := optmul v8 v1
    let v28 := optmul v1 v8
    let v29 := optadd v27 v28
    let v30 := optmul v17 v29
    let v31 := optadd v26 v30
    let v32 := optneg v31
    let v33 := some (W (2*(2*(2*a+1)+1)+1))
    let v34 := optmul v33 v3
    let v35 := optmul v25 v13
    let v36 := optadd v34 v35
    let v37 := optmul v20 v29
    let v38 := optmul v16 v1
    let v39 := optmul v8 v5
    let v40 := optadd v38 v39
    let v41 := optmul v5 v8
    let v42 := optmul v1 v16
    let v43 := optadd v41 v42
    let v44 := optadd v40 v43
    let v45 := optmul v17 v44
    let v46 := optadd v37 v45
    let v47 := optadd v36 v46
    let v48 := optneg v47
    (optSame v1 (W (8*i+0)) && (optSame v5 (W (8*i+1)) && (optSame v8 (W (8*i+2)) && (optSame v16 (W (8*i+3)) && (optSame v19 (W (8*i+4)) && (optSame v24 (W (8*i+5)) && (optSame v32 (W (8*i+6)) && (optSame v48 (W (8*i+7)) && true))))))))
  | .sin a =>
    let v0 := W (2*(2*(2*a)))
    let v1 := sinEndpointsDyadic v0 evaluationConfig
    let v2 := cosEndpointsDyadic v0 evaluationConfig
    let v3 := W (2*(2*(2*a))+1)
    let v4 := (IntervalDyadic.mul v2 v3).roundOut evaluationConfig.precision
    let v5 := W (2*(2*(2*a)+1))
    let v6 := (IntervalDyadic.mul v2 v5).roundOut evaluationConfig.precision
    let v7 := IntervalDyadic.neg v1
    let v8 := (IntervalDyadic.mul v7 v3).roundOut evaluationConfig.precision
    let v9 := (IntervalDyadic.mul v8 v5).roundOut evaluationConfig.precision
    let v10 := W (2*(2*(2*a)+1)+1)
    let v11 := (IntervalDyadic.mul v2 v10).roundOut evaluationConfig.precision
    let v12 := (IntervalDyadic.add v9 v11).roundOut evaluationConfig.precision
    let v13 := W (2*(2*(2*a+1)))
    let v14 := (IntervalDyadic.mul v2 v13).roundOut evaluationConfig.precision
    let v15 := (IntervalDyadic.mul v8 v13).roundOut evaluationConfig.precision
    let v16 := W (2*(2*(2*a+1))+1)
    let v17 := (IntervalDyadic.mul v2 v16).roundOut evaluationConfig.precision
    let v18 := (IntervalDyadic.add v15 v17).roundOut evaluationConfig.precision
    let v19 := (IntervalDyadic.mul v7 v5).roundOut evaluationConfig.precision
    let v20 := (IntervalDyadic.mul v19 v13).roundOut evaluationConfig.precision
    let v21 := W (2*(2*(2*a+1)+1))
    let v22 := (IntervalDyadic.mul v2 v21).roundOut evaluationConfig.precision
    let v23 := (IntervalDyadic.add v20 v22).roundOut evaluationConfig.precision
    let v24 := IntervalDyadic.neg v4
    let v25 := (IntervalDyadic.mul v24 v5).roundOut evaluationConfig.precision
    let v26 := (IntervalDyadic.mul v7 v10).roundOut evaluationConfig.precision
    let v27 := (IntervalDyadic.add v25 v26).roundOut evaluationConfig.precision
    let v28 := (IntervalDyadic.mul v27 v13).roundOut evaluationConfig.precision
    let v29 := (IntervalDyadic.mul v19 v16).roundOut evaluationConfig.precision
    let v30 := (IntervalDyadic.add v28 v29).roundOut evaluationConfig.precision
    let v31 := (IntervalDyadic.mul v8 v21).roundOut evaluationConfig.precision
    let v32 := W (2*(2*(2*a+1)+1)+1)
    let v33 := (IntervalDyadic.mul v2 v32).roundOut evaluationConfig.precision
    let v34 := (IntervalDyadic.add v31 v33).roundOut evaluationConfig.precision
    let v35 := (IntervalDyadic.add v30 v34).roundOut evaluationConfig.precision
    (same v1 (W (8*i+0)) && (same v4 (W (8*i+1)) && (same v6 (W (8*i+2)) && (same v12 (W (8*i+3)) && (same v14 (W (8*i+4)) && (same v18 (W (8*i+5)) && (same v23 (W (8*i+6)) && (same v35 (W (8*i+7)) && true))))))))
  | .cos a =>
    let v0 := W (2*(2*(2*a)))
    let v1 := cosEndpointsDyadic v0 evaluationConfig
    let v2 := sinEndpointsDyadic v0 evaluationConfig
    let v3 := IntervalDyadic.neg v2
    let v4 := W (2*(2*(2*a))+1)
    let v5 := (IntervalDyadic.mul v3 v4).roundOut evaluationConfig.precision
    let v6 := W (2*(2*(2*a)+1))
    let v7 := (IntervalDyadic.mul v3 v6).roundOut evaluationConfig.precision
    let v8 := (IntervalDyadic.mul v1 v4).roundOut evaluationConfig.precision
    let v9 := IntervalDyadic.neg v8
    let v10 := (IntervalDyadic.mul v9 v6).roundOut evaluationConfig.precision
    let v11 := W (2*(2*(2*a)+1)+1)
    let v12 := (IntervalDyadic.mul v3 v11).roundOut evaluationConfig.precision
    let v13 := (IntervalDyadic.add v10 v12).roundOut evaluationConfig.precision
    let v14 := W (2*(2*(2*a+1)))
    let v15 := (IntervalDyadic.mul v3 v14).roundOut evaluationConfig.precision
    let v16 := (IntervalDyadic.mul v9 v14).roundOut evaluationConfig.precision
    let v17 := W (2*(2*(2*a+1))+1)
    let v18 := (IntervalDyadic.mul v3 v17).roundOut evaluationConfig.precision
    let v19 := (IntervalDyadic.add v16 v18).roundOut evaluationConfig.precision
    let v20 := (IntervalDyadic.mul v1 v6).roundOut evaluationConfig.precision
    let v21 := IntervalDyadic.neg v20
    let v22 := (IntervalDyadic.mul v21 v14).roundOut evaluationConfig.precision
    let v23 := W (2*(2*(2*a+1)+1))
    let v24 := (IntervalDyadic.mul v3 v23).roundOut evaluationConfig.precision
    let v25 := (IntervalDyadic.add v22 v24).roundOut evaluationConfig.precision
    let v26 := (IntervalDyadic.mul v5 v6).roundOut evaluationConfig.precision
    let v27 := (IntervalDyadic.mul v1 v11).roundOut evaluationConfig.precision
    let v28 := (IntervalDyadic.add v26 v27).roundOut evaluationConfig.precision
    let v29 := IntervalDyadic.neg v28
    let v30 := (IntervalDyadic.mul v29 v14).roundOut evaluationConfig.precision
    let v31 := (IntervalDyadic.mul v21 v17).roundOut evaluationConfig.precision
    let v32 := (IntervalDyadic.add v30 v31).roundOut evaluationConfig.precision
    let v33 := (IntervalDyadic.mul v9 v23).roundOut evaluationConfig.precision
    let v34 := W (2*(2*(2*a+1)+1)+1)
    let v35 := (IntervalDyadic.mul v3 v34).roundOut evaluationConfig.precision
    let v36 := (IntervalDyadic.add v33 v35).roundOut evaluationConfig.precision
    let v37 := (IntervalDyadic.add v32 v36).roundOut evaluationConfig.precision
    (same v1 (W (8*i+0)) && (same v5 (W (8*i+1)) && (same v7 (W (8*i+2)) && (same v13 (W (8*i+3)) && (same v15 (W (8*i+4)) && (same v19 (W (8*i+5)) && (same v25 (W (8*i+6)) && (same v37 (W (8*i+7)) && true))))))))
  | .log a =>
    let v0 := some (W (2*(2*(2*a))))
    let v1 := optlog v0
    let v2 := some (W (2*(2*(2*a))+1))
    let v3 := optinv v0
    let v4 := optmul v2 v3
    let v5 := some (W (2*(2*(2*a)+1)))
    let v6 := optmul v5 v3
    let v7 := some (W (2*(2*(2*a)+1)+1))
    let v8 := optmul v7 v3
    let v9 := optmul v3 v3
    let v10 := optmul v2 v9
    let v11 := optneg v10
    let v12 := optmul v5 v11
    let v13 := optadd v8 v12
    let v14 := some (W (2*(2*(2*a+1))))
    let v15 := optmul v14 v3
    let v16 := some (W (2*(2*(2*a+1))+1))
    let v17 := optmul v16 v3
    let v18 := optmul v14 v11
    let v19 := optadd v17 v18
    let v20 := some (W (2*(2*(2*a+1)+1)))
    let v21 := optmul v20 v3
    let v22 := optmul v5 v9
    let v23 := optneg v22
    let v24 := optmul v14 v23
    let v25 := optadd v21 v24
    let v26 := some (W (2*(2*(2*a+1)+1)+1))
    let v27 := optmul v26 v3
    let v28 := optmul v20 v11
    let v29 := optadd v27 v28
    let v30 := optmul v16 v23
    let v31 := optmul v7 v9
    let v32 := optmul v11 v3
    let v33 := optmul v3 v11
    let v34 := optadd v32 v33
    let v35 := optmul v5 v34
    let v36 := optadd v31 v35
    let v37 := optneg v36
    let v38 := optmul v14 v37
    let v39 := optadd v30 v38
    let v40 := optadd v29 v39
    (optSame v1 (W (8*i+0)) && (optSame v4 (W (8*i+1)) && (optSame v6 (W (8*i+2)) && (optSame v13 (W (8*i+3)) && (optSame v15 (W (8*i+4)) && (optSame v19 (W (8*i+5)) && (optSame v25 (W (8*i+6)) && (optSame v40 (W (8*i+7)) && true))))))))
private theorem rawinv (W : ℕ → IntervalDyadic) (i a : ℕ) :
    register W 3 i (.inv a) = (gate W (8*i+0) (.inv (.var (2*(2*(2*a))))) && (gate W (8*i+1) (.neg (.mul (.var (2*(2*(2*a))+1)) (.mul (.inv (.var (2*(2*(2*a))))) (.inv (.var (2*(2*(2*a)))))))) && (gate W (8*i+2) (.neg (.mul (.var (2*(2*(2*a)+1))) (.mul (.inv (.var (2*(2*(2*a))))) (.inv (.var (2*(2*(2*a)))))))) && (gate W (8*i+3) (.neg (.add (.mul (.var (2*(2*(2*a)+1)+1)) (.mul (.inv (.var (2*(2*(2*a))))) (.inv (.var (2*(2*(2*a))))))) (.mul (.var (2*(2*(2*a)+1))) (.add (.mul (.neg (.mul (.var (2*(2*(2*a))+1)) (.mul (.inv (.var (2*(2*(2*a))))) (.inv (.var (2*(2*(2*a)))))))) (.inv (.var (2*(2*(2*a)))))) (.mul (.inv (.var (2*(2*(2*a))))) (.neg (.mul (.var (2*(2*(2*a))+1)) (.mul (.inv (.var (2*(2*(2*a))))) (.inv (.var (2*(2*(2*a))))))))))))) && (gate W (8*i+4) (.neg (.mul (.var (2*(2*(2*a+1)))) (.mul (.inv (.var (2*(2*(2*a))))) (.inv (.var (2*(2*(2*a)))))))) && (gate W (8*i+5) (.neg (.add (.mul (.var (2*(2*(2*a+1))+1)) (.mul (.inv (.var (2*(2*(2*a))))) (.inv (.var (2*(2*(2*a))))))) (.mul (.var (2*(2*(2*a+1)))) (.add (.mul (.neg (.mul (.var (2*(2*(2*a))+1)) (.mul (.inv (.var (2*(2*(2*a))))) (.inv (.var (2*(2*(2*a)))))))) (.inv (.var (2*(2*(2*a)))))) (.mul (.inv (.var (2*(2*(2*a))))) (.neg (.mul (.var (2*(2*(2*a))+1)) (.mul (.inv (.var (2*(2*(2*a))))) (.inv (.var (2*(2*(2*a))))))))))))) && (gate W (8*i+6) (.neg (.add (.mul (.var (2*(2*(2*a+1)+1))) (.mul (.inv (.var (2*(2*(2*a))))) (.inv (.var (2*(2*(2*a))))))) (.mul (.var (2*(2*(2*a+1)))) (.add (.mul (.neg (.mul (.var (2*(2*(2*a)+1))) (.mul (.inv (.var (2*(2*(2*a))))) (.inv (.var (2*(2*(2*a)))))))) (.inv (.var (2*(2*(2*a)))))) (.mul (.inv (.var (2*(2*(2*a))))) (.neg (.mul (.var (2*(2*(2*a)+1))) (.mul (.inv (.var (2*(2*(2*a))))) (.inv (.var (2*(2*(2*a))))))))))))) && (gate W (8*i+7) (.neg (.add (.add (.mul (.var (2*(2*(2*a+1)+1)+1)) (.mul (.inv (.var (2*(2*(2*a))))) (.inv (.var (2*(2*(2*a))))))) (.mul (.var (2*(2*(2*a+1)+1))) (.add (.mul (.neg (.mul (.var (2*(2*(2*a))+1)) (.mul (.inv (.var (2*(2*(2*a))))) (.inv (.var (2*(2*(2*a)))))))) (.inv (.var (2*(2*(2*a)))))) (.mul (.inv (.var (2*(2*(2*a))))) (.neg (.mul (.var (2*(2*(2*a))+1)) (.mul (.inv (.var (2*(2*(2*a))))) (.inv (.var (2*(2*(2*a)))))))))))) (.add (.mul (.var (2*(2*(2*a+1))+1)) (.add (.mul (.neg (.mul (.var (2*(2*(2*a)+1))) (.mul (.inv (.var (2*(2*(2*a))))) (.inv (.var (2*(2*(2*a)))))))) (.inv (.var (2*(2*(2*a)))))) (.mul (.inv (.var (2*(2*(2*a))))) (.neg (.mul (.var (2*(2*(2*a)+1))) (.mul (.inv (.var (2*(2*(2*a))))) (.inv (.var (2*(2*(2*a))))))))))) (.mul (.var (2*(2*(2*a+1)))) (.add (.add (.mul (.neg (.add (.mul (.var (2*(2*(2*a)+1)+1)) (.mul (.inv (.var (2*(2*(2*a))))) (.inv (.var (2*(2*(2*a))))))) (.mul (.var (2*(2*(2*a)+1))) (.add (.mul (.neg (.mul (.var (2*(2*(2*a))+1)) (.mul (.inv (.var (2*(2*(2*a))))) (.inv (.var (2*(2*(2*a)))))))) (.inv (.var (2*(2*(2*a)))))) (.mul (.inv (.var (2*(2*(2*a))))) (.neg (.mul (.var (2*(2*(2*a))+1)) (.mul (.inv (.var (2*(2*(2*a))))) (.inv (.var (2*(2*(2*a))))))))))))) (.inv (.var (2*(2*(2*a)))))) (.mul (.neg (.mul (.var (2*(2*(2*a)+1))) (.mul (.inv (.var (2*(2*(2*a))))) (.inv (.var (2*(2*(2*a)))))))) (.neg (.mul (.var (2*(2*(2*a))+1)) (.mul (.inv (.var (2*(2*(2*a))))) (.inv (.var (2*(2*(2*a)))))))))) (.add (.mul (.neg (.mul (.var (2*(2*(2*a))+1)) (.mul (.inv (.var (2*(2*(2*a))))) (.inv (.var (2*(2*(2*a)))))))) (.neg (.mul (.var (2*(2*(2*a)+1))) (.mul (.inv (.var (2*(2*(2*a))))) (.inv (.var (2*(2*(2*a))))))))) (.mul (.inv (.var (2*(2*(2*a))))) (.neg (.add (.mul (.var (2*(2*(2*a)+1)+1)) (.mul (.inv (.var (2*(2*(2*a))))) (.inv (.var (2*(2*(2*a))))))) (.mul (.var (2*(2*(2*a)+1))) (.add (.mul (.neg (.mul (.var (2*(2*(2*a))+1)) (.mul (.inv (.var (2*(2*(2*a))))) (.inv (.var (2*(2*(2*a)))))))) (.inv (.var (2*(2*(2*a)))))) (.mul (.inv (.var (2*(2*(2*a))))) (.neg (.mul (.var (2*(2*(2*a))+1)) (.mul (.inv (.var (2*(2*(2*a))))) (.inv (.var (2*(2*(2*a)))))))))))))))))))) && true)))))))) := rfl
private theorem rawlog (W : ℕ → IntervalDyadic) (i a : ℕ) :
    register W 3 i (.log a) = (gate W (8*i+0) (.log (.var (2*(2*(2*a))))) && (gate W (8*i+1) (.mul (.var (2*(2*(2*a))+1)) (.inv (.var (2*(2*(2*a)))))) && (gate W (8*i+2) (.mul (.var (2*(2*(2*a)+1))) (.inv (.var (2*(2*(2*a)))))) && (gate W (8*i+3) (.add (.mul (.var (2*(2*(2*a)+1)+1)) (.inv (.var (2*(2*(2*a)))))) (.mul (.var (2*(2*(2*a)+1))) (.neg (.mul (.var (2*(2*(2*a))+1)) (.mul (.inv (.var (2*(2*(2*a))))) (.inv (.var (2*(2*(2*a)))))))))) && (gate W (8*i+4) (.mul (.var (2*(2*(2*a+1)))) (.inv (.var (2*(2*(2*a)))))) && (gate W (8*i+5) (.add (.mul (.var (2*(2*(2*a+1))+1)) (.inv (.var (2*(2*(2*a)))))) (.mul (.var (2*(2*(2*a+1)))) (.neg (.mul (.var (2*(2*(2*a))+1)) (.mul (.inv (.var (2*(2*(2*a))))) (.inv (.var (2*(2*(2*a)))))))))) && (gate W (8*i+6) (.add (.mul (.var (2*(2*(2*a+1)+1))) (.inv (.var (2*(2*(2*a)))))) (.mul (.var (2*(2*(2*a+1)))) (.neg (.mul (.var (2*(2*(2*a)+1))) (.mul (.inv (.var (2*(2*(2*a))))) (.inv (.var (2*(2*(2*a)))))))))) && (gate W (8*i+7) (.add (.add (.mul (.var (2*(2*(2*a+1)+1)+1)) (.inv (.var (2*(2*(2*a)))))) (.mul (.var (2*(2*(2*a+1)+1))) (.neg (.mul (.var (2*(2*(2*a))+1)) (.mul (.inv (.var (2*(2*(2*a))))) (.inv (.var (2*(2*(2*a)))))))))) (.add (.mul (.var (2*(2*(2*a+1))+1)) (.neg (.mul (.var (2*(2*(2*a)+1))) (.mul (.inv (.var (2*(2*(2*a))))) (.inv (.var (2*(2*(2*a))))))))) (.mul (.var (2*(2*(2*a+1)))) (.neg (.add (.mul (.var (2*(2*(2*a)+1)+1)) (.mul (.inv (.var (2*(2*(2*a))))) (.inv (.var (2*(2*(2*a))))))) (.mul (.var (2*(2*(2*a)+1))) (.add (.mul (.neg (.mul (.var (2*(2*(2*a))+1)) (.mul (.inv (.var (2*(2*(2*a))))) (.inv (.var (2*(2*(2*a)))))))) (.inv (.var (2*(2*(2*a)))))) (.mul (.inv (.var (2*(2*(2*a))))) (.neg (.mul (.var (2*(2*(2*a))+1)) (.mul (.inv (.var (2*(2*(2*a))))) (.inv (.var (2*(2*(2*a)))))))))))))))) && true)))))))) := rfl
theorem full_eq (W : ℕ → IntervalDyadic) (i : ℕ) (s : Instruction) : full W i s = register W 3 i s := by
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
def f10 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) : Instruction → Bool
  | .constant q =>
    let v0 := IntervalDyadic.ofIntervalRat (IntervalRat.singleton 0) evaluationConfig.precision
    same v0 (G i 10)
  | .copy a =>
    let v0 := G a 10
    same v0 (G i 10)
  | .add a b =>
    let v0 := G a 10
    let v1 := G b 10
    let v2 := (IntervalDyadic.add v0 v1).roundOut evaluationConfig.precision
    same v2 (G i 10)
  | .mul a b =>
    let v0 := G a 10
    let v1 := G b 0
    let v2 := (IntervalDyadic.mul v0 v1).roundOut evaluationConfig.precision
    let v3 := G a 4
    let v4 := G b 1
    let v5 := (IntervalDyadic.mul v3 v4).roundOut evaluationConfig.precision
    let v6 := (IntervalDyadic.add v2 v5).roundOut evaluationConfig.precision
    let v7 := G a 4
    let v8 := G b 1
    let v9 := (IntervalDyadic.mul v7 v8).roundOut evaluationConfig.precision
    let v10 := G a 1
    let v11 := G b 4
    let v12 := (IntervalDyadic.mul v10 v11).roundOut evaluationConfig.precision
    let v13 := (IntervalDyadic.add v9 v12).roundOut evaluationConfig.precision
    let v14 := (IntervalDyadic.add v6 v13).roundOut evaluationConfig.precision
    let v15 := G a 4
    let v16 := G b 1
    let v17 := (IntervalDyadic.mul v15 v16).roundOut evaluationConfig.precision
    let v18 := G a 1
    let v19 := G b 4
    let v20 := (IntervalDyadic.mul v18 v19).roundOut evaluationConfig.precision
    let v21 := (IntervalDyadic.add v17 v20).roundOut evaluationConfig.precision
    let v22 := G a 1
    let v23 := G b 4
    let v24 := (IntervalDyadic.mul v22 v23).roundOut evaluationConfig.precision
    let v25 := G a 0
    let v26 := G b 10
    let v27 := (IntervalDyadic.mul v25 v26).roundOut evaluationConfig.precision
    let v28 := (IntervalDyadic.add v24 v27).roundOut evaluationConfig.precision
    let v29 := (IntervalDyadic.add v21 v28).roundOut evaluationConfig.precision
    let v30 := (IntervalDyadic.add v14 v29).roundOut evaluationConfig.precision
    same v30 (G i 10)
  | .neg a =>
    let v0 := G a 10
    let v1 := IntervalDyadic.neg v0
    same v1 (G i 10)
  | .inv a =>
    let v0 := some (G a 10)
    let v1 := some (G a 0)
    let v2 := optinv v1
    let v3 := optmul v2 v2
    let v4 := optmul v0 v3
    let v5 := some (G a 4)
    let v6 := some (G a 1)
    let v7 := optmul v6 v3
    let v8 := optneg v7
    let v9 := optmul v8 v2
    let v10 := optmul v2 v8
    let v11 := optadd v9 v10
    let v12 := optmul v5 v11
    let v13 := optadd v4 v12
    let v14 := some (G a 4)
    let v15 := some (G a 1)
    let v16 := optmul v15 v3
    let v17 := optneg v16
    let v18 := optmul v17 v2
    let v19 := optmul v2 v17
    let v20 := optadd v18 v19
    let v21 := optmul v14 v20
    let v22 := some (G a 1)
    let v23 := some (G a 4)
    let v24 := optmul v23 v3
    let v25 := optmul v15 v11
    let v26 := optadd v24 v25
    let v27 := optneg v26
    let v28 := optmul v27 v2
    let v29 := optmul v17 v8
    let v30 := optadd v28 v29
    let v31 := optmul v8 v17
    let v32 := optmul v2 v27
    let v33 := optadd v31 v32
    let v34 := optadd v30 v33
    let v35 := optmul v22 v34
    let v36 := optadd v21 v35
    let v37 := optadd v13 v36
    let v38 := optneg v37
    optSame v38 (G i 10)
  | .sin a =>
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
    let v12 := G a 1
    let v13 := (IntervalDyadic.mul v11 v12).roundOut evaluationConfig.precision
    let v14 := (IntervalDyadic.mul v8 v5).roundOut evaluationConfig.precision
    let v15 := G a 4
    let v16 := (IntervalDyadic.mul v14 v15).roundOut evaluationConfig.precision
    let v17 := (IntervalDyadic.add v13 v16).roundOut evaluationConfig.precision
    let v18 := (IntervalDyadic.mul v8 v2).roundOut evaluationConfig.precision
    let v19 := G a 4
    let v20 := (IntervalDyadic.mul v18 v19).roundOut evaluationConfig.precision
    let v21 := G a 10
    let v22 := (IntervalDyadic.mul v1 v21).roundOut evaluationConfig.precision
    let v23 := (IntervalDyadic.add v20 v22).roundOut evaluationConfig.precision
    let v24 := (IntervalDyadic.add v17 v23).roundOut evaluationConfig.precision
    same v24 (G i 10)
  | .cos a =>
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
    let v11 := IntervalDyadic.neg v10
    let v12 := G a 1
    let v13 := (IntervalDyadic.mul v11 v12).roundOut evaluationConfig.precision
    let v14 := (IntervalDyadic.mul v7 v5).roundOut evaluationConfig.precision
    let v15 := IntervalDyadic.neg v14
    let v16 := G a 4
    let v17 := (IntervalDyadic.mul v15 v16).roundOut evaluationConfig.precision
    let v18 := (IntervalDyadic.add v13 v17).roundOut evaluationConfig.precision
    let v19 := (IntervalDyadic.mul v7 v3).roundOut evaluationConfig.precision
    let v20 := IntervalDyadic.neg v19
    let v21 := G a 4
    let v22 := (IntervalDyadic.mul v20 v21).roundOut evaluationConfig.precision
    let v23 := G a 10
    let v24 := (IntervalDyadic.mul v2 v23).roundOut evaluationConfig.precision
    let v25 := (IntervalDyadic.add v22 v24).roundOut evaluationConfig.precision
    let v26 := (IntervalDyadic.add v18 v25).roundOut evaluationConfig.precision
    same v26 (G i 10)
  | .log a =>
    let v0 := some (G a 10)
    let v1 := some (G a 0)
    let v2 := optinv v1
    let v3 := optmul v0 v2
    let v4 := some (G a 4)
    let v5 := some (G a 1)
    let v6 := optmul v2 v2
    let v7 := optmul v5 v6
    let v8 := optneg v7
    let v9 := optmul v4 v8
    let v10 := optadd v3 v9
    let v11 := some (G a 4)
    let v12 := some (G a 1)
    let v13 := optmul v12 v6
    let v14 := optneg v13
    let v15 := optmul v11 v14
    let v16 := some (G a 1)
    let v17 := some (G a 4)
    let v18 := optmul v17 v6
    let v19 := optmul v8 v2
    let v20 := optmul v2 v8
    let v21 := optadd v19 v20
    let v22 := optmul v12 v21
    let v23 := optadd v18 v22
    let v24 := optneg v23
    let v25 := optmul v16 v24
    let v26 := optadd v15 v25
    let v27 := optadd v10 v26
    optSame v27 (G i 10)
def f11 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) : Instruction → Bool
  | .constant q =>
    let v0 := IntervalDyadic.ofIntervalRat (IntervalRat.singleton 0) evaluationConfig.precision
    same v0 (G i 11)
  | .copy a =>
    let v0 := G a 11
    same v0 (G i 11)
  | .add a b =>
    let v0 := G a 11
    let v1 := G b 11
    let v2 := (IntervalDyadic.add v0 v1).roundOut evaluationConfig.precision
    same v2 (G i 11)
  | .mul a b =>
    let v0 := G a 11
    let v1 := G b 0
    let v2 := (IntervalDyadic.mul v0 v1).roundOut evaluationConfig.precision
    let v3 := G a 4
    let v4 := G b 2
    let v5 := (IntervalDyadic.mul v3 v4).roundOut evaluationConfig.precision
    let v6 := (IntervalDyadic.add v2 v5).roundOut evaluationConfig.precision
    let v7 := G a 5
    let v8 := G b 1
    let v9 := (IntervalDyadic.mul v7 v8).roundOut evaluationConfig.precision
    let v10 := G a 1
    let v11 := G b 5
    let v12 := (IntervalDyadic.mul v10 v11).roundOut evaluationConfig.precision
    let v13 := (IntervalDyadic.add v9 v12).roundOut evaluationConfig.precision
    let v14 := (IntervalDyadic.add v6 v13).roundOut evaluationConfig.precision
    let v15 := G a 5
    let v16 := G b 1
    let v17 := (IntervalDyadic.mul v15 v16).roundOut evaluationConfig.precision
    let v18 := G a 1
    let v19 := G b 5
    let v20 := (IntervalDyadic.mul v18 v19).roundOut evaluationConfig.precision
    let v21 := (IntervalDyadic.add v17 v20).roundOut evaluationConfig.precision
    let v22 := G a 2
    let v23 := G b 4
    let v24 := (IntervalDyadic.mul v22 v23).roundOut evaluationConfig.precision
    let v25 := G a 0
    let v26 := G b 11
    let v27 := (IntervalDyadic.mul v25 v26).roundOut evaluationConfig.precision
    let v28 := (IntervalDyadic.add v24 v27).roundOut evaluationConfig.precision
    let v29 := (IntervalDyadic.add v21 v28).roundOut evaluationConfig.precision
    let v30 := (IntervalDyadic.add v14 v29).roundOut evaluationConfig.precision
    same v30 (G i 11)
  | .neg a =>
    let v0 := G a 11
    let v1 := IntervalDyadic.neg v0
    same v1 (G i 11)
  | .inv a =>
    let v0 := some (G a 11)
    let v1 := some (G a 0)
    let v2 := optinv v1
    let v3 := optmul v2 v2
    let v4 := optmul v0 v3
    let v5 := some (G a 4)
    let v6 := some (G a 2)
    let v7 := optmul v6 v3
    let v8 := optneg v7
    let v9 := optmul v8 v2
    let v10 := optmul v2 v8
    let v11 := optadd v9 v10
    let v12 := optmul v5 v11
    let v13 := optadd v4 v12
    let v14 := some (G a 5)
    let v15 := some (G a 1)
    let v16 := optmul v15 v3
    let v17 := optneg v16
    let v18 := optmul v17 v2
    let v19 := optmul v2 v17
    let v20 := optadd v18 v19
    let v21 := optmul v14 v20
    let v22 := some (G a 1)
    let v23 := some (G a 5)
    let v24 := optmul v23 v3
    let v25 := optmul v15 v11
    let v26 := optadd v24 v25
    let v27 := optneg v26
    let v28 := optmul v27 v2
    let v29 := optmul v17 v8
    let v30 := optadd v28 v29
    let v31 := optmul v8 v17
    let v32 := optmul v2 v27
    let v33 := optadd v31 v32
    let v34 := optadd v30 v33
    let v35 := optmul v22 v34
    let v36 := optadd v21 v35
    let v37 := optadd v13 v36
    let v38 := optneg v37
    optSame v38 (G i 11)
  | .sin a =>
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
    let v12 := G a 1
    let v13 := (IntervalDyadic.mul v11 v12).roundOut evaluationConfig.precision
    let v14 := (IntervalDyadic.mul v8 v5).roundOut evaluationConfig.precision
    let v15 := G a 5
    let v16 := (IntervalDyadic.mul v14 v15).roundOut evaluationConfig.precision
    let v17 := (IntervalDyadic.add v13 v16).roundOut evaluationConfig.precision
    let v18 := (IntervalDyadic.mul v8 v2).roundOut evaluationConfig.precision
    let v19 := G a 4
    let v20 := (IntervalDyadic.mul v18 v19).roundOut evaluationConfig.precision
    let v21 := G a 11
    let v22 := (IntervalDyadic.mul v1 v21).roundOut evaluationConfig.precision
    let v23 := (IntervalDyadic.add v20 v22).roundOut evaluationConfig.precision
    let v24 := (IntervalDyadic.add v17 v23).roundOut evaluationConfig.precision
    same v24 (G i 11)
  | .cos a =>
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
    let v11 := IntervalDyadic.neg v10
    let v12 := G a 1
    let v13 := (IntervalDyadic.mul v11 v12).roundOut evaluationConfig.precision
    let v14 := (IntervalDyadic.mul v7 v5).roundOut evaluationConfig.precision
    let v15 := IntervalDyadic.neg v14
    let v16 := G a 5
    let v17 := (IntervalDyadic.mul v15 v16).roundOut evaluationConfig.precision
    let v18 := (IntervalDyadic.add v13 v17).roundOut evaluationConfig.precision
    let v19 := (IntervalDyadic.mul v7 v3).roundOut evaluationConfig.precision
    let v20 := IntervalDyadic.neg v19
    let v21 := G a 4
    let v22 := (IntervalDyadic.mul v20 v21).roundOut evaluationConfig.precision
    let v23 := G a 11
    let v24 := (IntervalDyadic.mul v2 v23).roundOut evaluationConfig.precision
    let v25 := (IntervalDyadic.add v22 v24).roundOut evaluationConfig.precision
    let v26 := (IntervalDyadic.add v18 v25).roundOut evaluationConfig.precision
    same v26 (G i 11)
  | .log a =>
    let v0 := some (G a 11)
    let v1 := some (G a 0)
    let v2 := optinv v1
    let v3 := optmul v0 v2
    let v4 := some (G a 4)
    let v5 := some (G a 2)
    let v6 := optmul v2 v2
    let v7 := optmul v5 v6
    let v8 := optneg v7
    let v9 := optmul v4 v8
    let v10 := optadd v3 v9
    let v11 := some (G a 5)
    let v12 := some (G a 1)
    let v13 := optmul v12 v6
    let v14 := optneg v13
    let v15 := optmul v11 v14
    let v16 := some (G a 1)
    let v17 := some (G a 5)
    let v18 := optmul v17 v6
    let v19 := optmul v8 v2
    let v20 := optmul v2 v8
    let v21 := optadd v19 v20
    let v22 := optmul v12 v21
    let v23 := optadd v18 v22
    let v24 := optneg v23
    let v25 := optmul v16 v24
    let v26 := optadd v15 v25
    let v27 := optadd v10 v26
    optSame v27 (G i 11)
def f12 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) : Instruction → Bool
  | .constant q =>
    let v0 := IntervalDyadic.ofIntervalRat (IntervalRat.singleton 0) evaluationConfig.precision
    same v0 (G i 12)
  | .copy a =>
    let v0 := G a 12
    same v0 (G i 12)
  | .add a b =>
    let v0 := G a 12
    let v1 := G b 12
    let v2 := (IntervalDyadic.add v0 v1).roundOut evaluationConfig.precision
    same v2 (G i 12)
  | .mul a b =>
    let v0 := G a 12
    let v1 := G b 0
    let v2 := (IntervalDyadic.mul v0 v1).roundOut evaluationConfig.precision
    let v3 := G a 4
    let v4 := G b 3
    let v5 := (IntervalDyadic.mul v3 v4).roundOut evaluationConfig.precision
    let v6 := (IntervalDyadic.add v2 v5).roundOut evaluationConfig.precision
    let v7 := G a 6
    let v8 := G b 1
    let v9 := (IntervalDyadic.mul v7 v8).roundOut evaluationConfig.precision
    let v10 := G a 1
    let v11 := G b 6
    let v12 := (IntervalDyadic.mul v10 v11).roundOut evaluationConfig.precision
    let v13 := (IntervalDyadic.add v9 v12).roundOut evaluationConfig.precision
    let v14 := (IntervalDyadic.add v6 v13).roundOut evaluationConfig.precision
    let v15 := G a 6
    let v16 := G b 1
    let v17 := (IntervalDyadic.mul v15 v16).roundOut evaluationConfig.precision
    let v18 := G a 1
    let v19 := G b 6
    let v20 := (IntervalDyadic.mul v18 v19).roundOut evaluationConfig.precision
    let v21 := (IntervalDyadic.add v17 v20).roundOut evaluationConfig.precision
    let v22 := G a 3
    let v23 := G b 4
    let v24 := (IntervalDyadic.mul v22 v23).roundOut evaluationConfig.precision
    let v25 := G a 0
    let v26 := G b 12
    let v27 := (IntervalDyadic.mul v25 v26).roundOut evaluationConfig.precision
    let v28 := (IntervalDyadic.add v24 v27).roundOut evaluationConfig.precision
    let v29 := (IntervalDyadic.add v21 v28).roundOut evaluationConfig.precision
    let v30 := (IntervalDyadic.add v14 v29).roundOut evaluationConfig.precision
    same v30 (G i 12)
  | .neg a =>
    let v0 := G a 12
    let v1 := IntervalDyadic.neg v0
    same v1 (G i 12)
  | .inv a =>
    let v0 := some (G a 12)
    let v1 := some (G a 0)
    let v2 := optinv v1
    let v3 := optmul v2 v2
    let v4 := optmul v0 v3
    let v5 := some (G a 4)
    let v6 := some (G a 3)
    let v7 := optmul v6 v3
    let v8 := optneg v7
    let v9 := optmul v8 v2
    let v10 := optmul v2 v8
    let v11 := optadd v9 v10
    let v12 := optmul v5 v11
    let v13 := optadd v4 v12
    let v14 := some (G a 6)
    let v15 := some (G a 1)
    let v16 := optmul v15 v3
    let v17 := optneg v16
    let v18 := optmul v17 v2
    let v19 := optmul v2 v17
    let v20 := optadd v18 v19
    let v21 := optmul v14 v20
    let v22 := some (G a 1)
    let v23 := some (G a 6)
    let v24 := optmul v23 v3
    let v25 := optmul v15 v11
    let v26 := optadd v24 v25
    let v27 := optneg v26
    let v28 := optmul v27 v2
    let v29 := optmul v17 v8
    let v30 := optadd v28 v29
    let v31 := optmul v8 v17
    let v32 := optmul v2 v27
    let v33 := optadd v31 v32
    let v34 := optadd v30 v33
    let v35 := optmul v22 v34
    let v36 := optadd v21 v35
    let v37 := optadd v13 v36
    let v38 := optneg v37
    optSame v38 (G i 12)
  | .sin a =>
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
    let v12 := G a 1
    let v13 := (IntervalDyadic.mul v11 v12).roundOut evaluationConfig.precision
    let v14 := (IntervalDyadic.mul v8 v5).roundOut evaluationConfig.precision
    let v15 := G a 6
    let v16 := (IntervalDyadic.mul v14 v15).roundOut evaluationConfig.precision
    let v17 := (IntervalDyadic.add v13 v16).roundOut evaluationConfig.precision
    let v18 := (IntervalDyadic.mul v8 v2).roundOut evaluationConfig.precision
    let v19 := G a 4
    let v20 := (IntervalDyadic.mul v18 v19).roundOut evaluationConfig.precision
    let v21 := G a 12
    let v22 := (IntervalDyadic.mul v1 v21).roundOut evaluationConfig.precision
    let v23 := (IntervalDyadic.add v20 v22).roundOut evaluationConfig.precision
    let v24 := (IntervalDyadic.add v17 v23).roundOut evaluationConfig.precision
    same v24 (G i 12)
  | .cos a =>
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
    let v11 := IntervalDyadic.neg v10
    let v12 := G a 1
    let v13 := (IntervalDyadic.mul v11 v12).roundOut evaluationConfig.precision
    let v14 := (IntervalDyadic.mul v7 v5).roundOut evaluationConfig.precision
    let v15 := IntervalDyadic.neg v14
    let v16 := G a 6
    let v17 := (IntervalDyadic.mul v15 v16).roundOut evaluationConfig.precision
    let v18 := (IntervalDyadic.add v13 v17).roundOut evaluationConfig.precision
    let v19 := (IntervalDyadic.mul v7 v3).roundOut evaluationConfig.precision
    let v20 := IntervalDyadic.neg v19
    let v21 := G a 4
    let v22 := (IntervalDyadic.mul v20 v21).roundOut evaluationConfig.precision
    let v23 := G a 12
    let v24 := (IntervalDyadic.mul v2 v23).roundOut evaluationConfig.precision
    let v25 := (IntervalDyadic.add v22 v24).roundOut evaluationConfig.precision
    let v26 := (IntervalDyadic.add v18 v25).roundOut evaluationConfig.precision
    same v26 (G i 12)
  | .log a =>
    let v0 := some (G a 12)
    let v1 := some (G a 0)
    let v2 := optinv v1
    let v3 := optmul v0 v2
    let v4 := some (G a 4)
    let v5 := some (G a 3)
    let v6 := optmul v2 v2
    let v7 := optmul v5 v6
    let v8 := optneg v7
    let v9 := optmul v4 v8
    let v10 := optadd v3 v9
    let v11 := some (G a 6)
    let v12 := some (G a 1)
    let v13 := optmul v12 v6
    let v14 := optneg v13
    let v15 := optmul v11 v14
    let v16 := some (G a 1)
    let v17 := some (G a 6)
    let v18 := optmul v17 v6
    let v19 := optmul v8 v2
    let v20 := optmul v2 v8
    let v21 := optadd v19 v20
    let v22 := optmul v12 v21
    let v23 := optadd v18 v22
    let v24 := optneg v23
    let v25 := optmul v16 v24
    let v26 := optadd v15 v25
    let v27 := optadd v10 v26
    optSame v27 (G i 12)
def f13 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) : Instruction → Bool
  | .constant q =>
    let v0 := IntervalDyadic.ofIntervalRat (IntervalRat.singleton 0) evaluationConfig.precision
    same v0 (G i 13)
  | .copy a =>
    let v0 := G a 13
    same v0 (G i 13)
  | .add a b =>
    let v0 := G a 13
    let v1 := G b 13
    let v2 := (IntervalDyadic.add v0 v1).roundOut evaluationConfig.precision
    same v2 (G i 13)
  | .mul a b =>
    let v0 := G a 13
    let v1 := G b 0
    let v2 := (IntervalDyadic.mul v0 v1).roundOut evaluationConfig.precision
    let v3 := G a 5
    let v4 := G b 2
    let v5 := (IntervalDyadic.mul v3 v4).roundOut evaluationConfig.precision
    let v6 := (IntervalDyadic.add v2 v5).roundOut evaluationConfig.precision
    let v7 := G a 5
    let v8 := G b 2
    let v9 := (IntervalDyadic.mul v7 v8).roundOut evaluationConfig.precision
    let v10 := G a 1
    let v11 := G b 7
    let v12 := (IntervalDyadic.mul v10 v11).roundOut evaluationConfig.precision
    let v13 := (IntervalDyadic.add v9 v12).roundOut evaluationConfig.precision
    let v14 := (IntervalDyadic.add v6 v13).roundOut evaluationConfig.precision
    let v15 := G a 7
    let v16 := G b 1
    let v17 := (IntervalDyadic.mul v15 v16).roundOut evaluationConfig.precision
    let v18 := G a 2
    let v19 := G b 5
    let v20 := (IntervalDyadic.mul v18 v19).roundOut evaluationConfig.precision
    let v21 := (IntervalDyadic.add v17 v20).roundOut evaluationConfig.precision
    let v22 := G a 2
    let v23 := G b 5
    let v24 := (IntervalDyadic.mul v22 v23).roundOut evaluationConfig.precision
    let v25 := G a 0
    let v26 := G b 13
    let v27 := (IntervalDyadic.mul v25 v26).roundOut evaluationConfig.precision
    let v28 := (IntervalDyadic.add v24 v27).roundOut evaluationConfig.precision
    let v29 := (IntervalDyadic.add v21 v28).roundOut evaluationConfig.precision
    let v30 := (IntervalDyadic.add v14 v29).roundOut evaluationConfig.precision
    same v30 (G i 13)
  | .neg a =>
    let v0 := G a 13
    let v1 := IntervalDyadic.neg v0
    same v1 (G i 13)
  | .inv a =>
    let v0 := some (G a 13)
    let v1 := some (G a 0)
    let v2 := optinv v1
    let v3 := optmul v2 v2
    let v4 := optmul v0 v3
    let v5 := some (G a 5)
    let v6 := some (G a 2)
    let v7 := optmul v6 v3
    let v8 := optneg v7
    let v9 := optmul v8 v2
    let v10 := optmul v2 v8
    let v11 := optadd v9 v10
    let v12 := optmul v5 v11
    let v13 := optadd v4 v12
    let v14 := some (G a 5)
    let v15 := some (G a 2)
    let v16 := optmul v15 v3
    let v17 := optneg v16
    let v18 := optmul v17 v2
    let v19 := optmul v2 v17
    let v20 := optadd v18 v19
    let v21 := optmul v14 v20
    let v22 := some (G a 1)
    let v23 := some (G a 7)
    let v24 := optmul v23 v3
    let v25 := optmul v15 v11
    let v26 := optadd v24 v25
    let v27 := optneg v26
    let v28 := optmul v27 v2
    let v29 := optmul v17 v8
    let v30 := optadd v28 v29
    let v31 := optmul v8 v17
    let v32 := optmul v2 v27
    let v33 := optadd v31 v32
    let v34 := optadd v30 v33
    let v35 := optmul v22 v34
    let v36 := optadd v21 v35
    let v37 := optadd v13 v36
    let v38 := optneg v37
    optSame v38 (G i 13)
  | .sin a =>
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
    let v12 := G a 1
    let v13 := (IntervalDyadic.mul v11 v12).roundOut evaluationConfig.precision
    let v14 := (IntervalDyadic.mul v8 v5).roundOut evaluationConfig.precision
    let v15 := G a 5
    let v16 := (IntervalDyadic.mul v14 v15).roundOut evaluationConfig.precision
    let v17 := (IntervalDyadic.add v13 v16).roundOut evaluationConfig.precision
    let v18 := (IntervalDyadic.mul v8 v2).roundOut evaluationConfig.precision
    let v19 := G a 5
    let v20 := (IntervalDyadic.mul v18 v19).roundOut evaluationConfig.precision
    let v21 := G a 13
    let v22 := (IntervalDyadic.mul v1 v21).roundOut evaluationConfig.precision
    let v23 := (IntervalDyadic.add v20 v22).roundOut evaluationConfig.precision
    let v24 := (IntervalDyadic.add v17 v23).roundOut evaluationConfig.precision
    same v24 (G i 13)
  | .cos a =>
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
    let v11 := IntervalDyadic.neg v10
    let v12 := G a 1
    let v13 := (IntervalDyadic.mul v11 v12).roundOut evaluationConfig.precision
    let v14 := (IntervalDyadic.mul v7 v5).roundOut evaluationConfig.precision
    let v15 := IntervalDyadic.neg v14
    let v16 := G a 5
    let v17 := (IntervalDyadic.mul v15 v16).roundOut evaluationConfig.precision
    let v18 := (IntervalDyadic.add v13 v17).roundOut evaluationConfig.precision
    let v19 := (IntervalDyadic.mul v7 v3).roundOut evaluationConfig.precision
    let v20 := IntervalDyadic.neg v19
    let v21 := G a 5
    let v22 := (IntervalDyadic.mul v20 v21).roundOut evaluationConfig.precision
    let v23 := G a 13
    let v24 := (IntervalDyadic.mul v2 v23).roundOut evaluationConfig.precision
    let v25 := (IntervalDyadic.add v22 v24).roundOut evaluationConfig.precision
    let v26 := (IntervalDyadic.add v18 v25).roundOut evaluationConfig.precision
    same v26 (G i 13)
  | .log a =>
    let v0 := some (G a 13)
    let v1 := some (G a 0)
    let v2 := optinv v1
    let v3 := optmul v0 v2
    let v4 := some (G a 5)
    let v5 := some (G a 2)
    let v6 := optmul v2 v2
    let v7 := optmul v5 v6
    let v8 := optneg v7
    let v9 := optmul v4 v8
    let v10 := optadd v3 v9
    let v11 := some (G a 5)
    let v12 := some (G a 2)
    let v13 := optmul v12 v6
    let v14 := optneg v13
    let v15 := optmul v11 v14
    let v16 := some (G a 1)
    let v17 := some (G a 7)
    let v18 := optmul v17 v6
    let v19 := optmul v8 v2
    let v20 := optmul v2 v8
    let v21 := optadd v19 v20
    let v22 := optmul v12 v21
    let v23 := optadd v18 v22
    let v24 := optneg v23
    let v25 := optmul v16 v24
    let v26 := optadd v15 v25
    let v27 := optadd v10 v26
    optSame v27 (G i 13)
def f14 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) : Instruction → Bool
  | .constant q =>
    let v0 := IntervalDyadic.ofIntervalRat (IntervalRat.singleton 0) evaluationConfig.precision
    same v0 (G i 14)
  | .copy a =>
    let v0 := G a 14
    same v0 (G i 14)
  | .add a b =>
    let v0 := G a 14
    let v1 := G b 14
    let v2 := (IntervalDyadic.add v0 v1).roundOut evaluationConfig.precision
    same v2 (G i 14)
  | .mul a b =>
    let v0 := G a 14
    let v1 := G b 0
    let v2 := (IntervalDyadic.mul v0 v1).roundOut evaluationConfig.precision
    let v3 := G a 5
    let v4 := G b 3
    let v5 := (IntervalDyadic.mul v3 v4).roundOut evaluationConfig.precision
    let v6 := (IntervalDyadic.add v2 v5).roundOut evaluationConfig.precision
    let v7 := G a 6
    let v8 := G b 2
    let v9 := (IntervalDyadic.mul v7 v8).roundOut evaluationConfig.precision
    let v10 := G a 1
    let v11 := G b 8
    let v12 := (IntervalDyadic.mul v10 v11).roundOut evaluationConfig.precision
    let v13 := (IntervalDyadic.add v9 v12).roundOut evaluationConfig.precision
    let v14 := (IntervalDyadic.add v6 v13).roundOut evaluationConfig.precision
    let v15 := G a 8
    let v16 := G b 1
    let v17 := (IntervalDyadic.mul v15 v16).roundOut evaluationConfig.precision
    let v18 := G a 2
    let v19 := G b 6
    let v20 := (IntervalDyadic.mul v18 v19).roundOut evaluationConfig.precision
    let v21 := (IntervalDyadic.add v17 v20).roundOut evaluationConfig.precision
    let v22 := G a 3
    let v23 := G b 5
    let v24 := (IntervalDyadic.mul v22 v23).roundOut evaluationConfig.precision
    let v25 := G a 0
    let v26 := G b 14
    let v27 := (IntervalDyadic.mul v25 v26).roundOut evaluationConfig.precision
    let v28 := (IntervalDyadic.add v24 v27).roundOut evaluationConfig.precision
    let v29 := (IntervalDyadic.add v21 v28).roundOut evaluationConfig.precision
    let v30 := (IntervalDyadic.add v14 v29).roundOut evaluationConfig.precision
    same v30 (G i 14)
  | .neg a =>
    let v0 := G a 14
    let v1 := IntervalDyadic.neg v0
    same v1 (G i 14)
  | .inv a =>
    let v0 := some (G a 14)
    let v1 := some (G a 0)
    let v2 := optinv v1
    let v3 := optmul v2 v2
    let v4 := optmul v0 v3
    let v5 := some (G a 5)
    let v6 := some (G a 3)
    let v7 := optmul v6 v3
    let v8 := optneg v7
    let v9 := optmul v8 v2
    let v10 := optmul v2 v8
    let v11 := optadd v9 v10
    let v12 := optmul v5 v11
    let v13 := optadd v4 v12
    let v14 := some (G a 6)
    let v15 := some (G a 2)
    let v16 := optmul v15 v3
    let v17 := optneg v16
    let v18 := optmul v17 v2
    let v19 := optmul v2 v17
    let v20 := optadd v18 v19
    let v21 := optmul v14 v20
    let v22 := some (G a 1)
    let v23 := some (G a 8)
    let v24 := optmul v23 v3
    let v25 := optmul v15 v11
    let v26 := optadd v24 v25
    let v27 := optneg v26
    let v28 := optmul v27 v2
    let v29 := optmul v17 v8
    let v30 := optadd v28 v29
    let v31 := optmul v8 v17
    let v32 := optmul v2 v27
    let v33 := optadd v31 v32
    let v34 := optadd v30 v33
    let v35 := optmul v22 v34
    let v36 := optadd v21 v35
    let v37 := optadd v13 v36
    let v38 := optneg v37
    optSame v38 (G i 14)
  | .sin a =>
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
    let v12 := G a 1
    let v13 := (IntervalDyadic.mul v11 v12).roundOut evaluationConfig.precision
    let v14 := (IntervalDyadic.mul v8 v5).roundOut evaluationConfig.precision
    let v15 := G a 6
    let v16 := (IntervalDyadic.mul v14 v15).roundOut evaluationConfig.precision
    let v17 := (IntervalDyadic.add v13 v16).roundOut evaluationConfig.precision
    let v18 := (IntervalDyadic.mul v8 v2).roundOut evaluationConfig.precision
    let v19 := G a 5
    let v20 := (IntervalDyadic.mul v18 v19).roundOut evaluationConfig.precision
    let v21 := G a 14
    let v22 := (IntervalDyadic.mul v1 v21).roundOut evaluationConfig.precision
    let v23 := (IntervalDyadic.add v20 v22).roundOut evaluationConfig.precision
    let v24 := (IntervalDyadic.add v17 v23).roundOut evaluationConfig.precision
    same v24 (G i 14)
  | .cos a =>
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
    let v11 := IntervalDyadic.neg v10
    let v12 := G a 1
    let v13 := (IntervalDyadic.mul v11 v12).roundOut evaluationConfig.precision
    let v14 := (IntervalDyadic.mul v7 v5).roundOut evaluationConfig.precision
    let v15 := IntervalDyadic.neg v14
    let v16 := G a 6
    let v17 := (IntervalDyadic.mul v15 v16).roundOut evaluationConfig.precision
    let v18 := (IntervalDyadic.add v13 v17).roundOut evaluationConfig.precision
    let v19 := (IntervalDyadic.mul v7 v3).roundOut evaluationConfig.precision
    let v20 := IntervalDyadic.neg v19
    let v21 := G a 5
    let v22 := (IntervalDyadic.mul v20 v21).roundOut evaluationConfig.precision
    let v23 := G a 14
    let v24 := (IntervalDyadic.mul v2 v23).roundOut evaluationConfig.precision
    let v25 := (IntervalDyadic.add v22 v24).roundOut evaluationConfig.precision
    let v26 := (IntervalDyadic.add v18 v25).roundOut evaluationConfig.precision
    same v26 (G i 14)
  | .log a =>
    let v0 := some (G a 14)
    let v1 := some (G a 0)
    let v2 := optinv v1
    let v3 := optmul v0 v2
    let v4 := some (G a 5)
    let v5 := some (G a 3)
    let v6 := optmul v2 v2
    let v7 := optmul v5 v6
    let v8 := optneg v7
    let v9 := optmul v4 v8
    let v10 := optadd v3 v9
    let v11 := some (G a 6)
    let v12 := some (G a 2)
    let v13 := optmul v12 v6
    let v14 := optneg v13
    let v15 := optmul v11 v14
    let v16 := some (G a 1)
    let v17 := some (G a 8)
    let v18 := optmul v17 v6
    let v19 := optmul v8 v2
    let v20 := optmul v2 v8
    let v21 := optadd v19 v20
    let v22 := optmul v12 v21
    let v23 := optadd v18 v22
    let v24 := optneg v23
    let v25 := optmul v16 v24
    let v26 := optadd v15 v25
    let v27 := optadd v10 v26
    optSame v27 (G i 14)
def f15 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) : Instruction → Bool
  | .constant q =>
    let v0 := IntervalDyadic.ofIntervalRat (IntervalRat.singleton 0) evaluationConfig.precision
    same v0 (G i 15)
  | .copy a =>
    let v0 := G a 15
    same v0 (G i 15)
  | .add a b =>
    let v0 := G a 15
    let v1 := G b 15
    let v2 := (IntervalDyadic.add v0 v1).roundOut evaluationConfig.precision
    same v2 (G i 15)
  | .mul a b =>
    let v0 := G a 15
    let v1 := G b 0
    let v2 := (IntervalDyadic.mul v0 v1).roundOut evaluationConfig.precision
    let v3 := G a 6
    let v4 := G b 3
    let v5 := (IntervalDyadic.mul v3 v4).roundOut evaluationConfig.precision
    let v6 := (IntervalDyadic.add v2 v5).roundOut evaluationConfig.precision
    let v7 := G a 6
    let v8 := G b 3
    let v9 := (IntervalDyadic.mul v7 v8).roundOut evaluationConfig.precision
    let v10 := G a 1
    let v11 := G b 9
    let v12 := (IntervalDyadic.mul v10 v11).roundOut evaluationConfig.precision
    let v13 := (IntervalDyadic.add v9 v12).roundOut evaluationConfig.precision
    let v14 := (IntervalDyadic.add v6 v13).roundOut evaluationConfig.precision
    let v15 := G a 9
    let v16 := G b 1
    let v17 := (IntervalDyadic.mul v15 v16).roundOut evaluationConfig.precision
    let v18 := G a 3
    let v19 := G b 6
    let v20 := (IntervalDyadic.mul v18 v19).roundOut evaluationConfig.precision
    let v21 := (IntervalDyadic.add v17 v20).roundOut evaluationConfig.precision
    let v22 := G a 3
    let v23 := G b 6
    let v24 := (IntervalDyadic.mul v22 v23).roundOut evaluationConfig.precision
    let v25 := G a 0
    let v26 := G b 15
    let v27 := (IntervalDyadic.mul v25 v26).roundOut evaluationConfig.precision
    let v28 := (IntervalDyadic.add v24 v27).roundOut evaluationConfig.precision
    let v29 := (IntervalDyadic.add v21 v28).roundOut evaluationConfig.precision
    let v30 := (IntervalDyadic.add v14 v29).roundOut evaluationConfig.precision
    same v30 (G i 15)
  | .neg a =>
    let v0 := G a 15
    let v1 := IntervalDyadic.neg v0
    same v1 (G i 15)
  | .inv a =>
    let v0 := some (G a 15)
    let v1 := some (G a 0)
    let v2 := optinv v1
    let v3 := optmul v2 v2
    let v4 := optmul v0 v3
    let v5 := some (G a 6)
    let v6 := some (G a 3)
    let v7 := optmul v6 v3
    let v8 := optneg v7
    let v9 := optmul v8 v2
    let v10 := optmul v2 v8
    let v11 := optadd v9 v10
    let v12 := optmul v5 v11
    let v13 := optadd v4 v12
    let v14 := some (G a 6)
    let v15 := some (G a 3)
    let v16 := optmul v15 v3
    let v17 := optneg v16
    let v18 := optmul v17 v2
    let v19 := optmul v2 v17
    let v20 := optadd v18 v19
    let v21 := optmul v14 v20
    let v22 := some (G a 1)
    let v23 := some (G a 9)
    let v24 := optmul v23 v3
    let v25 := optmul v15 v11
    let v26 := optadd v24 v25
    let v27 := optneg v26
    let v28 := optmul v27 v2
    let v29 := optmul v17 v8
    let v30 := optadd v28 v29
    let v31 := optmul v8 v17
    let v32 := optmul v2 v27
    let v33 := optadd v31 v32
    let v34 := optadd v30 v33
    let v35 := optmul v22 v34
    let v36 := optadd v21 v35
    let v37 := optadd v13 v36
    let v38 := optneg v37
    optSame v38 (G i 15)
  | .sin a =>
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
    let v12 := G a 1
    let v13 := (IntervalDyadic.mul v11 v12).roundOut evaluationConfig.precision
    let v14 := (IntervalDyadic.mul v8 v5).roundOut evaluationConfig.precision
    let v15 := G a 6
    let v16 := (IntervalDyadic.mul v14 v15).roundOut evaluationConfig.precision
    let v17 := (IntervalDyadic.add v13 v16).roundOut evaluationConfig.precision
    let v18 := (IntervalDyadic.mul v8 v2).roundOut evaluationConfig.precision
    let v19 := G a 6
    let v20 := (IntervalDyadic.mul v18 v19).roundOut evaluationConfig.precision
    let v21 := G a 15
    let v22 := (IntervalDyadic.mul v1 v21).roundOut evaluationConfig.precision
    let v23 := (IntervalDyadic.add v20 v22).roundOut evaluationConfig.precision
    let v24 := (IntervalDyadic.add v17 v23).roundOut evaluationConfig.precision
    same v24 (G i 15)
  | .cos a =>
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
    let v11 := IntervalDyadic.neg v10
    let v12 := G a 1
    let v13 := (IntervalDyadic.mul v11 v12).roundOut evaluationConfig.precision
    let v14 := (IntervalDyadic.mul v7 v5).roundOut evaluationConfig.precision
    let v15 := IntervalDyadic.neg v14
    let v16 := G a 6
    let v17 := (IntervalDyadic.mul v15 v16).roundOut evaluationConfig.precision
    let v18 := (IntervalDyadic.add v13 v17).roundOut evaluationConfig.precision
    let v19 := (IntervalDyadic.mul v7 v3).roundOut evaluationConfig.precision
    let v20 := IntervalDyadic.neg v19
    let v21 := G a 6
    let v22 := (IntervalDyadic.mul v20 v21).roundOut evaluationConfig.precision
    let v23 := G a 15
    let v24 := (IntervalDyadic.mul v2 v23).roundOut evaluationConfig.precision
    let v25 := (IntervalDyadic.add v22 v24).roundOut evaluationConfig.precision
    let v26 := (IntervalDyadic.add v18 v25).roundOut evaluationConfig.precision
    same v26 (G i 15)
  | .log a =>
    let v0 := some (G a 15)
    let v1 := some (G a 0)
    let v2 := optinv v1
    let v3 := optmul v0 v2
    let v4 := some (G a 6)
    let v5 := some (G a 3)
    let v6 := optmul v2 v2
    let v7 := optmul v5 v6
    let v8 := optneg v7
    let v9 := optmul v4 v8
    let v10 := optadd v3 v9
    let v11 := some (G a 6)
    let v12 := some (G a 3)
    let v13 := optmul v12 v6
    let v14 := optneg v13
    let v15 := optmul v11 v14
    let v16 := some (G a 1)
    let v17 := some (G a 9)
    let v18 := optmul v17 v6
    let v19 := optmul v8 v2
    let v20 := optmul v2 v8
    let v21 := optadd v19 v20
    let v22 := optmul v12 v21
    let v23 := optadd v18 v22
    let v24 := optneg v23
    let v25 := optmul v16 v24
    let v26 := optadd v15 v25
    let v27 := optadd v10 v26
    optSame v27 (G i 15)
def f16 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) : Instruction → Bool
  | .constant q =>
    let v0 := IntervalDyadic.ofIntervalRat (IntervalRat.singleton 0) evaluationConfig.precision
    same v0 (G i 16)
  | .copy a =>
    let v0 := G a 16
    same v0 (G i 16)
  | .add a b =>
    let v0 := G a 16
    let v1 := G b 16
    let v2 := (IntervalDyadic.add v0 v1).roundOut evaluationConfig.precision
    same v2 (G i 16)
  | .mul a b =>
    let v0 := G a 16
    let v1 := G b 0
    let v2 := (IntervalDyadic.mul v0 v1).roundOut evaluationConfig.precision
    let v3 := G a 7
    let v4 := G b 2
    let v5 := (IntervalDyadic.mul v3 v4).roundOut evaluationConfig.precision
    let v6 := (IntervalDyadic.add v2 v5).roundOut evaluationConfig.precision
    let v7 := G a 7
    let v8 := G b 2
    let v9 := (IntervalDyadic.mul v7 v8).roundOut evaluationConfig.precision
    let v10 := G a 2
    let v11 := G b 7
    let v12 := (IntervalDyadic.mul v10 v11).roundOut evaluationConfig.precision
    let v13 := (IntervalDyadic.add v9 v12).roundOut evaluationConfig.precision
    let v14 := (IntervalDyadic.add v6 v13).roundOut evaluationConfig.precision
    let v15 := G a 7
    let v16 := G b 2
    let v17 := (IntervalDyadic.mul v15 v16).roundOut evaluationConfig.precision
    let v18 := G a 2
    let v19 := G b 7
    let v20 := (IntervalDyadic.mul v18 v19).roundOut evaluationConfig.precision
    let v21 := (IntervalDyadic.add v17 v20).roundOut evaluationConfig.precision
    let v22 := G a 2
    let v23 := G b 7
    let v24 := (IntervalDyadic.mul v22 v23).roundOut evaluationConfig.precision
    let v25 := G a 0
    let v26 := G b 16
    let v27 := (IntervalDyadic.mul v25 v26).roundOut evaluationConfig.precision
    let v28 := (IntervalDyadic.add v24 v27).roundOut evaluationConfig.precision
    let v29 := (IntervalDyadic.add v21 v28).roundOut evaluationConfig.precision
    let v30 := (IntervalDyadic.add v14 v29).roundOut evaluationConfig.precision
    same v30 (G i 16)
  | .neg a =>
    let v0 := G a 16
    let v1 := IntervalDyadic.neg v0
    same v1 (G i 16)
  | .inv a =>
    let v0 := some (G a 16)
    let v1 := some (G a 0)
    let v2 := optinv v1
    let v3 := optmul v2 v2
    let v4 := optmul v0 v3
    let v5 := some (G a 7)
    let v6 := some (G a 2)
    let v7 := optmul v6 v3
    let v8 := optneg v7
    let v9 := optmul v8 v2
    let v10 := optmul v2 v8
    let v11 := optadd v9 v10
    let v12 := optmul v5 v11
    let v13 := optadd v4 v12
    let v14 := some (G a 7)
    let v15 := some (G a 2)
    let v16 := optmul v15 v3
    let v17 := optneg v16
    let v18 := optmul v17 v2
    let v19 := optmul v2 v17
    let v20 := optadd v18 v19
    let v21 := optmul v14 v20
    let v22 := some (G a 2)
    let v23 := some (G a 7)
    let v24 := optmul v23 v3
    let v25 := optmul v15 v11
    let v26 := optadd v24 v25
    let v27 := optneg v26
    let v28 := optmul v27 v2
    let v29 := optmul v17 v8
    let v30 := optadd v28 v29
    let v31 := optmul v8 v17
    let v32 := optmul v2 v27
    let v33 := optadd v31 v32
    let v34 := optadd v30 v33
    let v35 := optmul v22 v34
    let v36 := optadd v21 v35
    let v37 := optadd v13 v36
    let v38 := optneg v37
    optSame v38 (G i 16)
  | .sin a =>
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
    let v12 := G a 2
    let v13 := (IntervalDyadic.mul v11 v12).roundOut evaluationConfig.precision
    let v14 := (IntervalDyadic.mul v8 v5).roundOut evaluationConfig.precision
    let v15 := G a 7
    let v16 := (IntervalDyadic.mul v14 v15).roundOut evaluationConfig.precision
    let v17 := (IntervalDyadic.add v13 v16).roundOut evaluationConfig.precision
    let v18 := (IntervalDyadic.mul v8 v2).roundOut evaluationConfig.precision
    let v19 := G a 7
    let v20 := (IntervalDyadic.mul v18 v19).roundOut evaluationConfig.precision
    let v21 := G a 16
    let v22 := (IntervalDyadic.mul v1 v21).roundOut evaluationConfig.precision
    let v23 := (IntervalDyadic.add v20 v22).roundOut evaluationConfig.precision
    let v24 := (IntervalDyadic.add v17 v23).roundOut evaluationConfig.precision
    same v24 (G i 16)
  | .cos a =>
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
    let v11 := IntervalDyadic.neg v10
    let v12 := G a 2
    let v13 := (IntervalDyadic.mul v11 v12).roundOut evaluationConfig.precision
    let v14 := (IntervalDyadic.mul v7 v5).roundOut evaluationConfig.precision
    let v15 := IntervalDyadic.neg v14
    let v16 := G a 7
    let v17 := (IntervalDyadic.mul v15 v16).roundOut evaluationConfig.precision
    let v18 := (IntervalDyadic.add v13 v17).roundOut evaluationConfig.precision
    let v19 := (IntervalDyadic.mul v7 v3).roundOut evaluationConfig.precision
    let v20 := IntervalDyadic.neg v19
    let v21 := G a 7
    let v22 := (IntervalDyadic.mul v20 v21).roundOut evaluationConfig.precision
    let v23 := G a 16
    let v24 := (IntervalDyadic.mul v2 v23).roundOut evaluationConfig.precision
    let v25 := (IntervalDyadic.add v22 v24).roundOut evaluationConfig.precision
    let v26 := (IntervalDyadic.add v18 v25).roundOut evaluationConfig.precision
    same v26 (G i 16)
  | .log a =>
    let v0 := some (G a 16)
    let v1 := some (G a 0)
    let v2 := optinv v1
    let v3 := optmul v0 v2
    let v4 := some (G a 7)
    let v5 := some (G a 2)
    let v6 := optmul v2 v2
    let v7 := optmul v5 v6
    let v8 := optneg v7
    let v9 := optmul v4 v8
    let v10 := optadd v3 v9
    let v11 := some (G a 7)
    let v12 := some (G a 2)
    let v13 := optmul v12 v6
    let v14 := optneg v13
    let v15 := optmul v11 v14
    let v16 := some (G a 2)
    let v17 := some (G a 7)
    let v18 := optmul v17 v6
    let v19 := optmul v8 v2
    let v20 := optmul v2 v8
    let v21 := optadd v19 v20
    let v22 := optmul v12 v21
    let v23 := optadd v18 v22
    let v24 := optneg v23
    let v25 := optmul v16 v24
    let v26 := optadd v15 v25
    let v27 := optadd v10 v26
    optSame v27 (G i 16)
def f17 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) : Instruction → Bool
  | .constant q =>
    let v0 := IntervalDyadic.ofIntervalRat (IntervalRat.singleton 0) evaluationConfig.precision
    same v0 (G i 17)
  | .copy a =>
    let v0 := G a 17
    same v0 (G i 17)
  | .add a b =>
    let v0 := G a 17
    let v1 := G b 17
    let v2 := (IntervalDyadic.add v0 v1).roundOut evaluationConfig.precision
    same v2 (G i 17)
  | .mul a b =>
    let v0 := G a 17
    let v1 := G b 0
    let v2 := (IntervalDyadic.mul v0 v1).roundOut evaluationConfig.precision
    let v3 := G a 7
    let v4 := G b 3
    let v5 := (IntervalDyadic.mul v3 v4).roundOut evaluationConfig.precision
    let v6 := (IntervalDyadic.add v2 v5).roundOut evaluationConfig.precision
    let v7 := G a 8
    let v8 := G b 2
    let v9 := (IntervalDyadic.mul v7 v8).roundOut evaluationConfig.precision
    let v10 := G a 2
    let v11 := G b 8
    let v12 := (IntervalDyadic.mul v10 v11).roundOut evaluationConfig.precision
    let v13 := (IntervalDyadic.add v9 v12).roundOut evaluationConfig.precision
    let v14 := (IntervalDyadic.add v6 v13).roundOut evaluationConfig.precision
    let v15 := G a 8
    let v16 := G b 2
    let v17 := (IntervalDyadic.mul v15 v16).roundOut evaluationConfig.precision
    let v18 := G a 2
    let v19 := G b 8
    let v20 := (IntervalDyadic.mul v18 v19).roundOut evaluationConfig.precision
    let v21 := (IntervalDyadic.add v17 v20).roundOut evaluationConfig.precision
    let v22 := G a 3
    let v23 := G b 7
    let v24 := (IntervalDyadic.mul v22 v23).roundOut evaluationConfig.precision
    let v25 := G a 0
    let v26 := G b 17
    let v27 := (IntervalDyadic.mul v25 v26).roundOut evaluationConfig.precision
    let v28 := (IntervalDyadic.add v24 v27).roundOut evaluationConfig.precision
    let v29 := (IntervalDyadic.add v21 v28).roundOut evaluationConfig.precision
    let v30 := (IntervalDyadic.add v14 v29).roundOut evaluationConfig.precision
    same v30 (G i 17)
  | .neg a =>
    let v0 := G a 17
    let v1 := IntervalDyadic.neg v0
    same v1 (G i 17)
  | .inv a =>
    let v0 := some (G a 17)
    let v1 := some (G a 0)
    let v2 := optinv v1
    let v3 := optmul v2 v2
    let v4 := optmul v0 v3
    let v5 := some (G a 7)
    let v6 := some (G a 3)
    let v7 := optmul v6 v3
    let v8 := optneg v7
    let v9 := optmul v8 v2
    let v10 := optmul v2 v8
    let v11 := optadd v9 v10
    let v12 := optmul v5 v11
    let v13 := optadd v4 v12
    let v14 := some (G a 8)
    let v15 := some (G a 2)
    let v16 := optmul v15 v3
    let v17 := optneg v16
    let v18 := optmul v17 v2
    let v19 := optmul v2 v17
    let v20 := optadd v18 v19
    let v21 := optmul v14 v20
    let v22 := some (G a 2)
    let v23 := some (G a 8)
    let v24 := optmul v23 v3
    let v25 := optmul v15 v11
    let v26 := optadd v24 v25
    let v27 := optneg v26
    let v28 := optmul v27 v2
    let v29 := optmul v17 v8
    let v30 := optadd v28 v29
    let v31 := optmul v8 v17
    let v32 := optmul v2 v27
    let v33 := optadd v31 v32
    let v34 := optadd v30 v33
    let v35 := optmul v22 v34
    let v36 := optadd v21 v35
    let v37 := optadd v13 v36
    let v38 := optneg v37
    optSame v38 (G i 17)
  | .sin a =>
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
    let v12 := G a 2
    let v13 := (IntervalDyadic.mul v11 v12).roundOut evaluationConfig.precision
    let v14 := (IntervalDyadic.mul v8 v5).roundOut evaluationConfig.precision
    let v15 := G a 8
    let v16 := (IntervalDyadic.mul v14 v15).roundOut evaluationConfig.precision
    let v17 := (IntervalDyadic.add v13 v16).roundOut evaluationConfig.precision
    let v18 := (IntervalDyadic.mul v8 v2).roundOut evaluationConfig.precision
    let v19 := G a 7
    let v20 := (IntervalDyadic.mul v18 v19).roundOut evaluationConfig.precision
    let v21 := G a 17
    let v22 := (IntervalDyadic.mul v1 v21).roundOut evaluationConfig.precision
    let v23 := (IntervalDyadic.add v20 v22).roundOut evaluationConfig.precision
    let v24 := (IntervalDyadic.add v17 v23).roundOut evaluationConfig.precision
    same v24 (G i 17)
  | .cos a =>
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
    let v11 := IntervalDyadic.neg v10
    let v12 := G a 2
    let v13 := (IntervalDyadic.mul v11 v12).roundOut evaluationConfig.precision
    let v14 := (IntervalDyadic.mul v7 v5).roundOut evaluationConfig.precision
    let v15 := IntervalDyadic.neg v14
    let v16 := G a 8
    let v17 := (IntervalDyadic.mul v15 v16).roundOut evaluationConfig.precision
    let v18 := (IntervalDyadic.add v13 v17).roundOut evaluationConfig.precision
    let v19 := (IntervalDyadic.mul v7 v3).roundOut evaluationConfig.precision
    let v20 := IntervalDyadic.neg v19
    let v21 := G a 7
    let v22 := (IntervalDyadic.mul v20 v21).roundOut evaluationConfig.precision
    let v23 := G a 17
    let v24 := (IntervalDyadic.mul v2 v23).roundOut evaluationConfig.precision
    let v25 := (IntervalDyadic.add v22 v24).roundOut evaluationConfig.precision
    let v26 := (IntervalDyadic.add v18 v25).roundOut evaluationConfig.precision
    same v26 (G i 17)
  | .log a =>
    let v0 := some (G a 17)
    let v1 := some (G a 0)
    let v2 := optinv v1
    let v3 := optmul v0 v2
    let v4 := some (G a 7)
    let v5 := some (G a 3)
    let v6 := optmul v2 v2
    let v7 := optmul v5 v6
    let v8 := optneg v7
    let v9 := optmul v4 v8
    let v10 := optadd v3 v9
    let v11 := some (G a 8)
    let v12 := some (G a 2)
    let v13 := optmul v12 v6
    let v14 := optneg v13
    let v15 := optmul v11 v14
    let v16 := some (G a 2)
    let v17 := some (G a 8)
    let v18 := optmul v17 v6
    let v19 := optmul v8 v2
    let v20 := optmul v2 v8
    let v21 := optadd v19 v20
    let v22 := optmul v12 v21
    let v23 := optadd v18 v22
    let v24 := optneg v23
    let v25 := optmul v16 v24
    let v26 := optadd v15 v25
    let v27 := optadd v10 v26
    optSame v27 (G i 17)
def f18 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) : Instruction → Bool
  | .constant q =>
    let v0 := IntervalDyadic.ofIntervalRat (IntervalRat.singleton 0) evaluationConfig.precision
    same v0 (G i 18)
  | .copy a =>
    let v0 := G a 18
    same v0 (G i 18)
  | .add a b =>
    let v0 := G a 18
    let v1 := G b 18
    let v2 := (IntervalDyadic.add v0 v1).roundOut evaluationConfig.precision
    same v2 (G i 18)
  | .mul a b =>
    let v0 := G a 18
    let v1 := G b 0
    let v2 := (IntervalDyadic.mul v0 v1).roundOut evaluationConfig.precision
    let v3 := G a 8
    let v4 := G b 3
    let v5 := (IntervalDyadic.mul v3 v4).roundOut evaluationConfig.precision
    let v6 := (IntervalDyadic.add v2 v5).roundOut evaluationConfig.precision
    let v7 := G a 8
    let v8 := G b 3
    let v9 := (IntervalDyadic.mul v7 v8).roundOut evaluationConfig.precision
    let v10 := G a 2
    let v11 := G b 9
    let v12 := (IntervalDyadic.mul v10 v11).roundOut evaluationConfig.precision
    let v13 := (IntervalDyadic.add v9 v12).roundOut evaluationConfig.precision
    let v14 := (IntervalDyadic.add v6 v13).roundOut evaluationConfig.precision
    let v15 := G a 9
    let v16 := G b 2
    let v17 := (IntervalDyadic.mul v15 v16).roundOut evaluationConfig.precision
    let v18 := G a 3
    let v19 := G b 8
    let v20 := (IntervalDyadic.mul v18 v19).roundOut evaluationConfig.precision
    let v21 := (IntervalDyadic.add v17 v20).roundOut evaluationConfig.precision
    let v22 := G a 3
    let v23 := G b 8
    let v24 := (IntervalDyadic.mul v22 v23).roundOut evaluationConfig.precision
    let v25 := G a 0
    let v26 := G b 18
    let v27 := (IntervalDyadic.mul v25 v26).roundOut evaluationConfig.precision
    let v28 := (IntervalDyadic.add v24 v27).roundOut evaluationConfig.precision
    let v29 := (IntervalDyadic.add v21 v28).roundOut evaluationConfig.precision
    let v30 := (IntervalDyadic.add v14 v29).roundOut evaluationConfig.precision
    same v30 (G i 18)
  | .neg a =>
    let v0 := G a 18
    let v1 := IntervalDyadic.neg v0
    same v1 (G i 18)
  | .inv a =>
    let v0 := some (G a 18)
    let v1 := some (G a 0)
    let v2 := optinv v1
    let v3 := optmul v2 v2
    let v4 := optmul v0 v3
    let v5 := some (G a 8)
    let v6 := some (G a 3)
    let v7 := optmul v6 v3
    let v8 := optneg v7
    let v9 := optmul v8 v2
    let v10 := optmul v2 v8
    let v11 := optadd v9 v10
    let v12 := optmul v5 v11
    let v13 := optadd v4 v12
    let v14 := some (G a 8)
    let v15 := some (G a 3)
    let v16 := optmul v15 v3
    let v17 := optneg v16
    let v18 := optmul v17 v2
    let v19 := optmul v2 v17
    let v20 := optadd v18 v19
    let v21 := optmul v14 v20
    let v22 := some (G a 2)
    let v23 := some (G a 9)
    let v24 := optmul v23 v3
    let v25 := optmul v15 v11
    let v26 := optadd v24 v25
    let v27 := optneg v26
    let v28 := optmul v27 v2
    let v29 := optmul v17 v8
    let v30 := optadd v28 v29
    let v31 := optmul v8 v17
    let v32 := optmul v2 v27
    let v33 := optadd v31 v32
    let v34 := optadd v30 v33
    let v35 := optmul v22 v34
    let v36 := optadd v21 v35
    let v37 := optadd v13 v36
    let v38 := optneg v37
    optSame v38 (G i 18)
  | .sin a =>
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
    let v12 := G a 2
    let v13 := (IntervalDyadic.mul v11 v12).roundOut evaluationConfig.precision
    let v14 := (IntervalDyadic.mul v8 v5).roundOut evaluationConfig.precision
    let v15 := G a 8
    let v16 := (IntervalDyadic.mul v14 v15).roundOut evaluationConfig.precision
    let v17 := (IntervalDyadic.add v13 v16).roundOut evaluationConfig.precision
    let v18 := (IntervalDyadic.mul v8 v2).roundOut evaluationConfig.precision
    let v19 := G a 8
    let v20 := (IntervalDyadic.mul v18 v19).roundOut evaluationConfig.precision
    let v21 := G a 18
    let v22 := (IntervalDyadic.mul v1 v21).roundOut evaluationConfig.precision
    let v23 := (IntervalDyadic.add v20 v22).roundOut evaluationConfig.precision
    let v24 := (IntervalDyadic.add v17 v23).roundOut evaluationConfig.precision
    same v24 (G i 18)
  | .cos a =>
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
    let v11 := IntervalDyadic.neg v10
    let v12 := G a 2
    let v13 := (IntervalDyadic.mul v11 v12).roundOut evaluationConfig.precision
    let v14 := (IntervalDyadic.mul v7 v5).roundOut evaluationConfig.precision
    let v15 := IntervalDyadic.neg v14
    let v16 := G a 8
    let v17 := (IntervalDyadic.mul v15 v16).roundOut evaluationConfig.precision
    let v18 := (IntervalDyadic.add v13 v17).roundOut evaluationConfig.precision
    let v19 := (IntervalDyadic.mul v7 v3).roundOut evaluationConfig.precision
    let v20 := IntervalDyadic.neg v19
    let v21 := G a 8
    let v22 := (IntervalDyadic.mul v20 v21).roundOut evaluationConfig.precision
    let v23 := G a 18
    let v24 := (IntervalDyadic.mul v2 v23).roundOut evaluationConfig.precision
    let v25 := (IntervalDyadic.add v22 v24).roundOut evaluationConfig.precision
    let v26 := (IntervalDyadic.add v18 v25).roundOut evaluationConfig.precision
    same v26 (G i 18)
  | .log a =>
    let v0 := some (G a 18)
    let v1 := some (G a 0)
    let v2 := optinv v1
    let v3 := optmul v0 v2
    let v4 := some (G a 8)
    let v5 := some (G a 3)
    let v6 := optmul v2 v2
    let v7 := optmul v5 v6
    let v8 := optneg v7
    let v9 := optmul v4 v8
    let v10 := optadd v3 v9
    let v11 := some (G a 8)
    let v12 := some (G a 3)
    let v13 := optmul v12 v6
    let v14 := optneg v13
    let v15 := optmul v11 v14
    let v16 := some (G a 2)
    let v17 := some (G a 9)
    let v18 := optmul v17 v6
    let v19 := optmul v8 v2
    let v20 := optmul v2 v8
    let v21 := optadd v19 v20
    let v22 := optmul v12 v21
    let v23 := optadd v18 v22
    let v24 := optneg v23
    let v25 := optmul v16 v24
    let v26 := optadd v15 v25
    let v27 := optadd v10 v26
    optSame v27 (G i 18)
def f19 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) : Instruction → Bool
  | .constant q =>
    let v0 := IntervalDyadic.ofIntervalRat (IntervalRat.singleton 0) evaluationConfig.precision
    same v0 (G i 19)
  | .copy a =>
    let v0 := G a 19
    same v0 (G i 19)
  | .add a b =>
    let v0 := G a 19
    let v1 := G b 19
    let v2 := (IntervalDyadic.add v0 v1).roundOut evaluationConfig.precision
    same v2 (G i 19)
  | .mul a b =>
    let v0 := G a 19
    let v1 := G b 0
    let v2 := (IntervalDyadic.mul v0 v1).roundOut evaluationConfig.precision
    let v3 := G a 9
    let v4 := G b 3
    let v5 := (IntervalDyadic.mul v3 v4).roundOut evaluationConfig.precision
    let v6 := (IntervalDyadic.add v2 v5).roundOut evaluationConfig.precision
    let v7 := G a 9
    let v8 := G b 3
    let v9 := (IntervalDyadic.mul v7 v8).roundOut evaluationConfig.precision
    let v10 := G a 3
    let v11 := G b 9
    let v12 := (IntervalDyadic.mul v10 v11).roundOut evaluationConfig.precision
    let v13 := (IntervalDyadic.add v9 v12).roundOut evaluationConfig.precision
    let v14 := (IntervalDyadic.add v6 v13).roundOut evaluationConfig.precision
    let v15 := G a 9
    let v16 := G b 3
    let v17 := (IntervalDyadic.mul v15 v16).roundOut evaluationConfig.precision
    let v18 := G a 3
    let v19 := G b 9
    let v20 := (IntervalDyadic.mul v18 v19).roundOut evaluationConfig.precision
    let v21 := (IntervalDyadic.add v17 v20).roundOut evaluationConfig.precision
    let v22 := G a 3
    let v23 := G b 9
    let v24 := (IntervalDyadic.mul v22 v23).roundOut evaluationConfig.precision
    let v25 := G a 0
    let v26 := G b 19
    let v27 := (IntervalDyadic.mul v25 v26).roundOut evaluationConfig.precision
    let v28 := (IntervalDyadic.add v24 v27).roundOut evaluationConfig.precision
    let v29 := (IntervalDyadic.add v21 v28).roundOut evaluationConfig.precision
    let v30 := (IntervalDyadic.add v14 v29).roundOut evaluationConfig.precision
    same v30 (G i 19)
  | .neg a =>
    let v0 := G a 19
    let v1 := IntervalDyadic.neg v0
    same v1 (G i 19)
  | .inv a =>
    let v0 := some (G a 19)
    let v1 := some (G a 0)
    let v2 := optinv v1
    let v3 := optmul v2 v2
    let v4 := optmul v0 v3
    let v5 := some (G a 9)
    let v6 := some (G a 3)
    let v7 := optmul v6 v3
    let v8 := optneg v7
    let v9 := optmul v8 v2
    let v10 := optmul v2 v8
    let v11 := optadd v9 v10
    let v12 := optmul v5 v11
    let v13 := optadd v4 v12
    let v14 := some (G a 9)
    let v15 := some (G a 3)
    let v16 := optmul v15 v3
    let v17 := optneg v16
    let v18 := optmul v17 v2
    let v19 := optmul v2 v17
    let v20 := optadd v18 v19
    let v21 := optmul v14 v20
    let v22 := some (G a 3)
    let v23 := some (G a 9)
    let v24 := optmul v23 v3
    let v25 := optmul v15 v11
    let v26 := optadd v24 v25
    let v27 := optneg v26
    let v28 := optmul v27 v2
    let v29 := optmul v17 v8
    let v30 := optadd v28 v29
    let v31 := optmul v8 v17
    let v32 := optmul v2 v27
    let v33 := optadd v31 v32
    let v34 := optadd v30 v33
    let v35 := optmul v22 v34
    let v36 := optadd v21 v35
    let v37 := optadd v13 v36
    let v38 := optneg v37
    optSame v38 (G i 19)
  | .sin a =>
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
    let v12 := G a 3
    let v13 := (IntervalDyadic.mul v11 v12).roundOut evaluationConfig.precision
    let v14 := (IntervalDyadic.mul v8 v5).roundOut evaluationConfig.precision
    let v15 := G a 9
    let v16 := (IntervalDyadic.mul v14 v15).roundOut evaluationConfig.precision
    let v17 := (IntervalDyadic.add v13 v16).roundOut evaluationConfig.precision
    let v18 := (IntervalDyadic.mul v8 v2).roundOut evaluationConfig.precision
    let v19 := G a 9
    let v20 := (IntervalDyadic.mul v18 v19).roundOut evaluationConfig.precision
    let v21 := G a 19
    let v22 := (IntervalDyadic.mul v1 v21).roundOut evaluationConfig.precision
    let v23 := (IntervalDyadic.add v20 v22).roundOut evaluationConfig.precision
    let v24 := (IntervalDyadic.add v17 v23).roundOut evaluationConfig.precision
    same v24 (G i 19)
  | .cos a =>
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
    let v11 := IntervalDyadic.neg v10
    let v12 := G a 3
    let v13 := (IntervalDyadic.mul v11 v12).roundOut evaluationConfig.precision
    let v14 := (IntervalDyadic.mul v7 v5).roundOut evaluationConfig.precision
    let v15 := IntervalDyadic.neg v14
    let v16 := G a 9
    let v17 := (IntervalDyadic.mul v15 v16).roundOut evaluationConfig.precision
    let v18 := (IntervalDyadic.add v13 v17).roundOut evaluationConfig.precision
    let v19 := (IntervalDyadic.mul v7 v3).roundOut evaluationConfig.precision
    let v20 := IntervalDyadic.neg v19
    let v21 := G a 9
    let v22 := (IntervalDyadic.mul v20 v21).roundOut evaluationConfig.precision
    let v23 := G a 19
    let v24 := (IntervalDyadic.mul v2 v23).roundOut evaluationConfig.precision
    let v25 := (IntervalDyadic.add v22 v24).roundOut evaluationConfig.precision
    let v26 := (IntervalDyadic.add v18 v25).roundOut evaluationConfig.precision
    same v26 (G i 19)
  | .log a =>
    let v0 := some (G a 19)
    let v1 := some (G a 0)
    let v2 := optinv v1
    let v3 := optmul v0 v2
    let v4 := some (G a 9)
    let v5 := some (G a 3)
    let v6 := optmul v2 v2
    let v7 := optmul v5 v6
    let v8 := optneg v7
    let v9 := optmul v4 v8
    let v10 := optadd v3 v9
    let v11 := some (G a 9)
    let v12 := some (G a 3)
    let v13 := optmul v12 v6
    let v14 := optneg v13
    let v15 := optmul v11 v14
    let v16 := some (G a 3)
    let v17 := some (G a 9)
    let v18 := optmul v17 v6
    let v19 := optmul v8 v2
    let v20 := optmul v2 v8
    let v21 := optadd v19 v20
    let v22 := optmul v12 v21
    let v23 := optadd v18 v22
    let v24 := optneg v23
    let v25 := optmul v16 v24
    let v26 := optadd v15 v25
    let v27 := optadd v10 v26
    optSame v27 (G i 19)
def allFields (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) (s : Instruction) : Bool :=
  (f0 G i s && (f1 G i s && (f2 G i s && (f3 G i s && (f4 G i s && (f5 G i s && (f6 G i s && (f7 G i s && (f8 G i s && (f9 G i s && (f10 G i s && (f11 G i s && (f12 G i s && (f13 G i s && (f14 G i s && (f15 G i s && (f16 G i s && (f17 G i s && (f18 G i s && (f19 G i s && true))))))))))))))))))))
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
private theorem ok10 {G i s} (h : allFields G i s = true) : f10 G i s = true := by
  simp only [allFields,Bool.and_eq_true] at h
  exact h.2.2.2.2.2.2.2.2.2.2.1
private theorem ok11 {G i s} (h : allFields G i s = true) : f11 G i s = true := by
  simp only [allFields,Bool.and_eq_true] at h
  exact h.2.2.2.2.2.2.2.2.2.2.2.1
private theorem ok12 {G i s} (h : allFields G i s = true) : f12 G i s = true := by
  simp only [allFields,Bool.and_eq_true] at h
  exact h.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem ok13 {G i s} (h : allFields G i s = true) : f13 G i s = true := by
  simp only [allFields,Bool.and_eq_true] at h
  exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem ok14 {G i s} (h : allFields G i s = true) : f14 G i s = true := by
  simp only [allFields,Bool.and_eq_true] at h
  exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem ok15 {G i s} (h : allFields G i s = true) : f15 G i s = true := by
  simp only [allFields,Bool.and_eq_true] at h
  exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem ok16 {G i s} (h : allFields G i s = true) : f16 G i s = true := by
  simp only [allFields,Bool.and_eq_true] at h
  exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem ok17 {G i s} (h : allFields G i s = true) : f17 G i s = true := by
  simp only [allFields,Bool.and_eq_true] at h
  exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem ok18 {G i s} (h : allFields G i s = true) : f18 G i s = true := by
  simp only [allFields,Bool.and_eq_true] at h
  exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem ok19 {G i s} (h : allFields G i s = true) : f19 G i s = true := by
  simp only [allFields,Bool.and_eq_true] at h
  exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
def view (slots : ℕ → ℕ) (G : ℕ → ℕ → IntervalDyadic) (j : ℕ) := G (j/8) (slots (j%8))
private theorem inSlot0 (slots : ℕ → ℕ) (G : ℕ → ℕ → IntervalDyadic) (r : ℕ) :
    view slots G (2*(2*(2*r))) = G r (slots 0) := by
  simp only [view,show (2*(2*(2*r)))/8=r by omega,show (2*(2*(2*r)))%8=0 by omega]
private theorem outSlot0 (slots : ℕ → ℕ) (G : ℕ → ℕ → IntervalDyadic) (r : ℕ) :
    view slots G (8*r+0) = G r (slots 0) := by
  simp only [view,show (8*r+0)/8=r by omega,show (8*r+0)%8=0 by omega]
private theorem inSlot1 (slots : ℕ → ℕ) (G : ℕ → ℕ → IntervalDyadic) (r : ℕ) :
    view slots G (2*(2*(2*r))+1) = G r (slots 1) := by
  simp only [view,show (2*(2*(2*r))+1)/8=r by omega,show (2*(2*(2*r))+1)%8=1 by omega]
private theorem outSlot1 (slots : ℕ → ℕ) (G : ℕ → ℕ → IntervalDyadic) (r : ℕ) :
    view slots G (8*r+1) = G r (slots 1) := by
  simp only [view,show (8*r+1)/8=r by omega,show (8*r+1)%8=1 by omega]
private theorem inSlot2 (slots : ℕ → ℕ) (G : ℕ → ℕ → IntervalDyadic) (r : ℕ) :
    view slots G (2*(2*(2*r)+1)) = G r (slots 2) := by
  simp only [view,show (2*(2*(2*r)+1))/8=r by omega,show (2*(2*(2*r)+1))%8=2 by omega]
private theorem outSlot2 (slots : ℕ → ℕ) (G : ℕ → ℕ → IntervalDyadic) (r : ℕ) :
    view slots G (8*r+2) = G r (slots 2) := by
  simp only [view,show (8*r+2)/8=r by omega,show (8*r+2)%8=2 by omega]
private theorem inSlot3 (slots : ℕ → ℕ) (G : ℕ → ℕ → IntervalDyadic) (r : ℕ) :
    view slots G (2*(2*(2*r)+1)+1) = G r (slots 3) := by
  simp only [view,show (2*(2*(2*r)+1)+1)/8=r by omega,show (2*(2*(2*r)+1)+1)%8=3 by omega]
private theorem outSlot3 (slots : ℕ → ℕ) (G : ℕ → ℕ → IntervalDyadic) (r : ℕ) :
    view slots G (8*r+3) = G r (slots 3) := by
  simp only [view,show (8*r+3)/8=r by omega,show (8*r+3)%8=3 by omega]
private theorem inSlot4 (slots : ℕ → ℕ) (G : ℕ → ℕ → IntervalDyadic) (r : ℕ) :
    view slots G (2*(2*(2*r+1))) = G r (slots 4) := by
  simp only [view,show (2*(2*(2*r+1)))/8=r by omega,show (2*(2*(2*r+1)))%8=4 by omega]
private theorem outSlot4 (slots : ℕ → ℕ) (G : ℕ → ℕ → IntervalDyadic) (r : ℕ) :
    view slots G (8*r+4) = G r (slots 4) := by
  simp only [view,show (8*r+4)/8=r by omega,show (8*r+4)%8=4 by omega]
private theorem inSlot5 (slots : ℕ → ℕ) (G : ℕ → ℕ → IntervalDyadic) (r : ℕ) :
    view slots G (2*(2*(2*r+1))+1) = G r (slots 5) := by
  simp only [view,show (2*(2*(2*r+1))+1)/8=r by omega,show (2*(2*(2*r+1))+1)%8=5 by omega]
private theorem outSlot5 (slots : ℕ → ℕ) (G : ℕ → ℕ → IntervalDyadic) (r : ℕ) :
    view slots G (8*r+5) = G r (slots 5) := by
  simp only [view,show (8*r+5)/8=r by omega,show (8*r+5)%8=5 by omega]
private theorem inSlot6 (slots : ℕ → ℕ) (G : ℕ → ℕ → IntervalDyadic) (r : ℕ) :
    view slots G (2*(2*(2*r+1)+1)) = G r (slots 6) := by
  simp only [view,show (2*(2*(2*r+1)+1))/8=r by omega,show (2*(2*(2*r+1)+1))%8=6 by omega]
private theorem outSlot6 (slots : ℕ → ℕ) (G : ℕ → ℕ → IntervalDyadic) (r : ℕ) :
    view slots G (8*r+6) = G r (slots 6) := by
  simp only [view,show (8*r+6)/8=r by omega,show (8*r+6)%8=6 by omega]
private theorem inSlot7 (slots : ℕ → ℕ) (G : ℕ → ℕ → IntervalDyadic) (r : ℕ) :
    view slots G (2*(2*(2*r+1)+1)+1) = G r (slots 7) := by
  simp only [view,show (2*(2*(2*r+1)+1)+1)/8=r by omega,show (2*(2*(2*r+1)+1)+1)%8=7 by omega]
private theorem outSlot7 (slots : ℕ → ℕ) (G : ℕ → ℕ → IntervalDyadic) (r : ℕ) :
    view slots G (8*r+7) = G r (slots 7) := by
  simp only [view,show (8*r+7)/8=r by omega,show (8*r+7)%8=7 by omega]
def slots000 : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 4
  | 4 => 1
  | 5 => 4
  | 6 => 4
  | 7 => 10
  | _ => 0
abbrev view000 := view slots000
private theorem expand000 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) (s : Instruction) :
    register (view000 G) 3 i s = (f0 G i s && (f1 G i s && (f1 G i s && (f4 G i s && (f1 G i s && (f4 G i s && (f4 G i s && (f10 G i s && true)))))))) := by
  rw [← full_eq]
  cases s <;> simp only [full,f0,f1,f4,f10,inSlot0,outSlot0,inSlot1,outSlot1,inSlot2,outSlot2,inSlot3,outSlot3,inSlot4,outSlot4,inSlot5,outSlot5,inSlot6,outSlot6,inSlot7,outSlot7,slots000]
theorem project000 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) (s : Instruction)
    (h : allFields G i s = true) : register (view000 G) 3 i s = true := by
  rw [expand000]
  simp only [ok0 h,ok1 h,ok4 h,ok10 h,Bool.true_and]
def slots001 : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | 3 => 5
  | 4 => 1
  | 5 => 5
  | 6 => 4
  | 7 => 11
  | _ => 0
abbrev view001 := view slots001
private theorem expand001 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) (s : Instruction) :
    register (view001 G) 3 i s = (f0 G i s && (f2 G i s && (f1 G i s && (f5 G i s && (f1 G i s && (f5 G i s && (f4 G i s && (f11 G i s && true)))))))) := by
  rw [← full_eq]
  cases s <;> simp only [full,f0,f1,f2,f4,f5,f11,inSlot0,outSlot0,inSlot1,outSlot1,inSlot2,outSlot2,inSlot3,outSlot3,inSlot4,outSlot4,inSlot5,outSlot5,inSlot6,outSlot6,inSlot7,outSlot7,slots001]
theorem project001 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) (s : Instruction)
    (h : allFields G i s = true) : register (view001 G) 3 i s = true := by
  rw [expand001]
  simp only [ok0 h,ok1 h,ok2 h,ok4 h,ok5 h,ok11 h,Bool.true_and]
def slots002 : ℕ → ℕ
  | 0 => 0
  | 1 => 3
  | 2 => 1
  | 3 => 6
  | 4 => 1
  | 5 => 6
  | 6 => 4
  | 7 => 12
  | _ => 0
abbrev view002 := view slots002
private theorem expand002 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) (s : Instruction) :
    register (view002 G) 3 i s = (f0 G i s && (f3 G i s && (f1 G i s && (f6 G i s && (f1 G i s && (f6 G i s && (f4 G i s && (f12 G i s && true)))))))) := by
  rw [← full_eq]
  cases s <;> simp only [full,f0,f1,f3,f4,f6,f12,inSlot0,outSlot0,inSlot1,outSlot1,inSlot2,outSlot2,inSlot3,outSlot3,inSlot4,outSlot4,inSlot5,outSlot5,inSlot6,outSlot6,inSlot7,outSlot7,slots002]
theorem project002 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) (s : Instruction)
    (h : allFields G i s = true) : register (view002 G) 3 i s = true := by
  rw [expand002]
  simp only [ok0 h,ok1 h,ok3 h,ok4 h,ok6 h,ok12 h,Bool.true_and]
def slots011 : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | 2 => 2
  | 3 => 7
  | 4 => 1
  | 5 => 5
  | 6 => 5
  | 7 => 13
  | _ => 0
abbrev view011 := view slots011
private theorem expand011 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) (s : Instruction) :
    register (view011 G) 3 i s = (f0 G i s && (f2 G i s && (f2 G i s && (f7 G i s && (f1 G i s && (f5 G i s && (f5 G i s && (f13 G i s && true)))))))) := by
  rw [← full_eq]
  cases s <;> simp only [full,f0,f1,f2,f5,f7,f13,inSlot0,outSlot0,inSlot1,outSlot1,inSlot2,outSlot2,inSlot3,outSlot3,inSlot4,outSlot4,inSlot5,outSlot5,inSlot6,outSlot6,inSlot7,outSlot7,slots011]
theorem project011 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) (s : Instruction)
    (h : allFields G i s = true) : register (view011 G) 3 i s = true := by
  rw [expand011]
  simp only [ok0 h,ok1 h,ok2 h,ok5 h,ok7 h,ok13 h,Bool.true_and]
def slots012 : ℕ → ℕ
  | 0 => 0
  | 1 => 3
  | 2 => 2
  | 3 => 8
  | 4 => 1
  | 5 => 6
  | 6 => 5
  | 7 => 14
  | _ => 0
abbrev view012 := view slots012
private theorem expand012 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) (s : Instruction) :
    register (view012 G) 3 i s = (f0 G i s && (f3 G i s && (f2 G i s && (f8 G i s && (f1 G i s && (f6 G i s && (f5 G i s && (f14 G i s && true)))))))) := by
  rw [← full_eq]
  cases s <;> simp only [full,f0,f1,f2,f3,f5,f6,f8,f14,inSlot0,outSlot0,inSlot1,outSlot1,inSlot2,outSlot2,inSlot3,outSlot3,inSlot4,outSlot4,inSlot5,outSlot5,inSlot6,outSlot6,inSlot7,outSlot7,slots012]
theorem project012 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) (s : Instruction)
    (h : allFields G i s = true) : register (view012 G) 3 i s = true := by
  rw [expand012]
  simp only [ok0 h,ok1 h,ok2 h,ok3 h,ok5 h,ok6 h,ok8 h,ok14 h,Bool.true_and]
def slots022 : ℕ → ℕ
  | 0 => 0
  | 1 => 3
  | 2 => 3
  | 3 => 9
  | 4 => 1
  | 5 => 6
  | 6 => 6
  | 7 => 15
  | _ => 0
abbrev view022 := view slots022
private theorem expand022 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) (s : Instruction) :
    register (view022 G) 3 i s = (f0 G i s && (f3 G i s && (f3 G i s && (f9 G i s && (f1 G i s && (f6 G i s && (f6 G i s && (f15 G i s && true)))))))) := by
  rw [← full_eq]
  cases s <;> simp only [full,f0,f1,f3,f6,f9,f15,inSlot0,outSlot0,inSlot1,outSlot1,inSlot2,outSlot2,inSlot3,outSlot3,inSlot4,outSlot4,inSlot5,outSlot5,inSlot6,outSlot6,inSlot7,outSlot7,slots022]
theorem project022 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) (s : Instruction)
    (h : allFields G i s = true) : register (view022 G) 3 i s = true := by
  rw [expand022]
  simp only [ok0 h,ok1 h,ok3 h,ok6 h,ok9 h,ok15 h,Bool.true_and]
def slots111 : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | 2 => 2
  | 3 => 7
  | 4 => 2
  | 5 => 7
  | 6 => 7
  | 7 => 16
  | _ => 0
abbrev view111 := view slots111
private theorem expand111 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) (s : Instruction) :
    register (view111 G) 3 i s = (f0 G i s && (f2 G i s && (f2 G i s && (f7 G i s && (f2 G i s && (f7 G i s && (f7 G i s && (f16 G i s && true)))))))) := by
  rw [← full_eq]
  cases s <;> simp only [full,f0,f2,f7,f16,inSlot0,outSlot0,inSlot1,outSlot1,inSlot2,outSlot2,inSlot3,outSlot3,inSlot4,outSlot4,inSlot5,outSlot5,inSlot6,outSlot6,inSlot7,outSlot7,slots111]
theorem project111 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) (s : Instruction)
    (h : allFields G i s = true) : register (view111 G) 3 i s = true := by
  rw [expand111]
  simp only [ok0 h,ok2 h,ok7 h,ok16 h,Bool.true_and]
def slots112 : ℕ → ℕ
  | 0 => 0
  | 1 => 3
  | 2 => 2
  | 3 => 8
  | 4 => 2
  | 5 => 8
  | 6 => 7
  | 7 => 17
  | _ => 0
abbrev view112 := view slots112
private theorem expand112 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) (s : Instruction) :
    register (view112 G) 3 i s = (f0 G i s && (f3 G i s && (f2 G i s && (f8 G i s && (f2 G i s && (f8 G i s && (f7 G i s && (f17 G i s && true)))))))) := by
  rw [← full_eq]
  cases s <;> simp only [full,f0,f2,f3,f7,f8,f17,inSlot0,outSlot0,inSlot1,outSlot1,inSlot2,outSlot2,inSlot3,outSlot3,inSlot4,outSlot4,inSlot5,outSlot5,inSlot6,outSlot6,inSlot7,outSlot7,slots112]
theorem project112 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) (s : Instruction)
    (h : allFields G i s = true) : register (view112 G) 3 i s = true := by
  rw [expand112]
  simp only [ok0 h,ok2 h,ok3 h,ok7 h,ok8 h,ok17 h,Bool.true_and]
def slots122 : ℕ → ℕ
  | 0 => 0
  | 1 => 3
  | 2 => 3
  | 3 => 9
  | 4 => 2
  | 5 => 8
  | 6 => 8
  | 7 => 18
  | _ => 0
abbrev view122 := view slots122
private theorem expand122 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) (s : Instruction) :
    register (view122 G) 3 i s = (f0 G i s && (f3 G i s && (f3 G i s && (f9 G i s && (f2 G i s && (f8 G i s && (f8 G i s && (f18 G i s && true)))))))) := by
  rw [← full_eq]
  cases s <;> simp only [full,f0,f2,f3,f8,f9,f18,inSlot0,outSlot0,inSlot1,outSlot1,inSlot2,outSlot2,inSlot3,outSlot3,inSlot4,outSlot4,inSlot5,outSlot5,inSlot6,outSlot6,inSlot7,outSlot7,slots122]
theorem project122 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) (s : Instruction)
    (h : allFields G i s = true) : register (view122 G) 3 i s = true := by
  rw [expand122]
  simp only [ok0 h,ok2 h,ok3 h,ok8 h,ok9 h,ok18 h,Bool.true_and]
def slots222 : ℕ → ℕ
  | 0 => 0
  | 1 => 3
  | 2 => 3
  | 3 => 9
  | 4 => 3
  | 5 => 9
  | 6 => 9
  | 7 => 19
  | _ => 0
abbrev view222 := view slots222
private theorem expand222 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) (s : Instruction) :
    register (view222 G) 3 i s = (f0 G i s && (f3 G i s && (f3 G i s && (f9 G i s && (f3 G i s && (f9 G i s && (f9 G i s && (f19 G i s && true)))))))) := by
  rw [← full_eq]
  cases s <;> simp only [full,f0,f3,f9,f19,inSlot0,outSlot0,inSlot1,outSlot1,inSlot2,outSlot2,inSlot3,outSlot3,inSlot4,outSlot4,inSlot5,outSlot5,inSlot6,outSlot6,inSlot7,outSlot7,slots222]
theorem project222 (G : ℕ → ℕ → IntervalDyadic) (i : ℕ) (s : Instruction)
    (h : allFields G i s = true) : register (view222 G) 3 i s = true := by
  rw [expand222]
  simp only [ok0 h,ok3 h,ok9 h,ok19 h,Bool.true_and]
end SectorJet.Fields3

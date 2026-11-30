/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale7.SectorCircuit
import Smale7.CheckedQuadratic
import Smale7.Generated.CoverLeaves

/-! Numerical replay of every fixed V/M/Q/T leaf. This executable does not
assert a covering theorem or identify the finite function with the analytic
sector action. All input boxes and centres come from the immutable archive. -/

open LeanCert.Core LeanCert.Engine Smale7 Smale7.C07

def Smale7.C07.evaluationConfig : DyadicConfig := { precision := -100, taylorDepth := 30 }

structure NumericLeaf where
  line : Nat
  kind : String
  lo : Fin 3 → ℚ
  hi : Fin 3 → ℚ
  centre : Fin 3 → ℚ
  radius : Fin 3 → ℚ
  deriving Inhabited

def decodeRat (s : String) : Option ℚ := do
  match s.splitOn "/" with
  | [a,b] =>
    let n ← a.toInt?
    let d ← b.toNat?
    if d == 0 then none else return (n : ℚ) / d
  | _ => none

def decodeLeaf (row : String) : Option NumericLeaf := do
  match row.splitOn ":" with
  | [line,kind,a,b,c,d,e,f,g,h,i,j,k,l] =>
    let line ← line.toNat?
    let q ← #[a,b,c,d,e,f,g,h,i,j,k,l].mapM decodeRat
    return ⟨line,kind,![q[0]!,q[2]!,q[4]!],![q[1]!,q[3]!,q[5]!],
      ![q[6]!,q[7]!,q[8]!],![q[9]!,q[10]!,q[11]!]⟩
  | _ => none

def leafInput (leaf : NumericLeaf) (centre : Bool) : Array IntervalDyadic :=
  (Array.ofFn fun i : Fin 3 =>
    if centre then interval (leaf.centre i) (leaf.centre i)
    else interval (leaf.lo i) (leaf.hi i)) ++ constantInputs

def derivativeInput (input : Array IntervalDyadic) (ds : Array Nat) : Array IntervalDyadic :=
  let block := 2 ^ ds.size
  Array.ofFn fun k : Fin (block * input.size) =>
    if k.val % block = 0 then arrayEnv input (k.val / block)
    else
      let seed := (List.range ds.size).any fun j =>
        k.val % block == 2 ^ (ds.size - 1 - j) && k.val / block == ds[j]!
      IntervalDyadic.singleton (LeanCert.Core.Dyadic.ofInt (if seed then 1 else 0))

def sampleJet (programs : Array ExpressionProgram) (input : Array IntervalDyadic)
    (ds : Array Nat) : Except String (Array IntervalDyadic) :=
  let block := 2 ^ ds.size
  match runExpressionArray evaluationConfig programs[ds.size]! (derivativeInput input ds) with
  | none => .error s!"domain check failed at derivative {ds}"
  | some output => .ok (Array.ofFn fun k : Fin block => arrayEnv output (block * sectorOutput + k))

def hessianPairs : Array (Array Nat) := #[#[0,0],#[1,1],#[2,2],#[0,1],#[0,2],#[1,2]]
def thirdTriples : Array (Array Nat) :=
  #[#[0,0,0],#[0,0,1],#[0,0,2],#[0,1,1],#[0,1,2],#[0,2,2],#[1,1,1],#[1,1,2],#[1,2,2],#[2,2,2]]

def thirdIndex (i j k : Nat) : Nat :=
  let a := min (min i j) k
  let c := max (max i j) k
  match a, i+j+k-a-c, c with
  | 0,0,0 => 0 | 0,0,1 => 1 | 0,0,2 => 2 | 0,1,1 => 3 | 0,1,2 => 4
  | 0,2,2 => 5 | 1,1,1 => 6 | 1,1,2 => 7 | 1,2,2 => 8 | 2,2,2 => 9
  | _,_,_ => 0

def asSymmetric (a : Array IntervalDyadic) : Symmetric3 IntervalDyadic :=
  ⟨a[0]!,a[1]!,a[2]!,a[3]!,a[4]!,a[5]!⟩

def matrixEntry (A : Symmetric3 ℚ) (i j : Nat) : ℚ :=
  match i,j with
  | 0,0 => A.xx | 1,1 => A.yy | 2,2 => A.zz
  | 0,1 | 1,0 => A.xy | 0,2 | 2,0 => A.xz | 1,2 | 2,1 => A.yz
  | _,_ => 0

def intervalMidpoint (I : IntervalDyadic) : ℚ := (I.lo.toRat + I.hi.toRat) / 2
def scale : ℚ := 3602879701896397 / 36028797018963968

def quadraticBound (centre : ℚ) (g : Fin 3 → IntervalDyadic) (radius : Fin 3 → ℚ)
    (H : Symmetric3 IntervalDyadic) : Except String ℚ := do
  let lambda : Fin 3 → ℚ := ![
    H.xx.lo.toRat - intervalDeviation H.xy 0 / scale - intervalDeviation H.xz 0 / scale,
    H.yy.lo.toRat - scale * intervalDeviation H.xy 0 - intervalDeviation H.yz 0,
    H.zz.lo.toRat - scale * intervalDeviation H.xz 0 - intervalDeviation H.yz 0]
  if !checkLowerMatrix H (diagonalMatrix lambda) scale then
    throw "diagonal witness check failed"
  let diagonal := diagonalLower centre g radius lambda
  let bxy := intervalMidpoint H.xy
  let bxz := intervalMidpoint H.xz
  let byz := intervalMidpoint H.yz
  let A : Symmetric3 ℚ := ⟨
    H.xx.lo.toRat - intervalDeviation H.xy bxy / scale - intervalDeviation H.xz bxz / scale,
    H.yy.lo.toRat - scale * intervalDeviation H.xy bxy - intervalDeviation H.yz byz,
    H.zz.lo.toRat - scale * intervalDeviation H.xz bxz - intervalDeviation H.yz byz,
    bxy,bxz,byz⟩
  if !checkLowerMatrix H A scale then throw "matrix witness check failed"
  if A.xx ≤ 0 then return diagonal
  let u := A.xy / A.xx
  let v := A.xz / A.xx
  let q := A.yy - A.xx*u^2
  if q ≤ 0 then return diagonal
  let w := (A.yz - A.xx*u*v) / q
  let r := A.zz - q*w^2 - A.xx*v^2
  if r < 0 then return diagonal
  let L : LDLWitness := ⟨A.xx,q,r,u,v,w⟩
  if !checkLDL A L then throw "LDL witness check failed"
  let mut probe : Array ℚ := #[0,0,0]
  for _ in [:24] do
    for i in List.finRange 3 do
      let mut row := intervalMidpoint (g i)
      for j in List.finRange 3 do
        if i != j then row := row + matrixEntry A i j * probe[j.val]!
      let rad := radius i
      probe := probe.set! i.val (min rad (max (-rad) (-row / matrixEntry A i i)))
  let plane := supportingLower centre g radius (fun i => probe[i.val]!) A
  return max diagonal plane

def replayLeaf (programs : Array ExpressionProgram) (leaf : NumericLeaf) : Except String ℚ := do
  if !(List.finRange 3).all (fun i => leaf.lo i ≤ leaf.centre i &&
      leaf.centre i ≤ leaf.hi i && 0 ≤ leaf.radius i &&
      leaf.centre i - leaf.lo i ≤ leaf.radius i && leaf.hi i - leaf.centre i ≤ leaf.radius i) then
    throw "invalid centre or radius"
  let box := leafInput leaf false
  let point := leafInput leaf true
  if leaf.kind == "V" then
    let jet ← sampleJet programs box #[]
    return jet[0]!.lo.toRat
  if leaf.kind == "M" then
    let value ← sampleJet programs point #[]
    let mut lower := value[0]!.lo.toRat
    for i in List.finRange 3 do
      let jet ← sampleJet programs box #[i]
      lower := lower - leaf.radius i * intervalDeviation jet[1]! 0
    return lower
  let mut gradient : Array IntervalDyadic := #[]
  let mut centre : ℚ := 0
  for i in List.finRange 3 do
    let jet ← sampleJet programs point #[i]
    centre := jet[0]!.lo.toRat
    gradient := gradient.push jet[1]!
  let mut hessian : Array IntervalDyadic := #[]
  if leaf.kind == "Q" then
    for ds in hessianPairs do
      let jet ← sampleJet programs box ds
      hessian := hessian.push jet[3]!
  else if leaf.kind == "T" then
    let mut third : Array IntervalDyadic := #[]
    for ds in thirdTriples do
      let jet ← sampleJet programs box ds
      third := third.push jet[7]!
    for ds in hessianPairs do
      let jet ← sampleJet programs point ds
      let mut error : ℚ := 0
      for j in List.finRange 3 do
        error := error + leaf.radius j *
          intervalDeviation third[thirdIndex ds[0]! ds[1]! j]! 0
      hessian := hessian.push (interval (jet[3]!.lo.toRat - error) (jet[3]!.hi.toRat + error))
  else throw "unexpected leaf kind"
  quadraticBound centre (fun i => gradient[i.val]!) leaf.radius (asSymmetric hessian)

def main (args : List String) : IO Unit := do
  let some leaves := numericalLeavesEncoding.splitOn "\n" |>.toArray.mapM decodeLeaf
    | throw (IO.userError "leaf decoding failed")
  unless leaves.size == 6886 do throw (IO.userError "wrong leaf count")
  let start := (args[0]?.bind String.toNat?).getD 0
  let stop := (args[1]?.bind String.toNat?).getD leaves.size
  unless start ≤ stop && stop ≤ leaves.size do throw (IO.userError "invalid replay range")
  let p0 := sectorExpressionProgram
  let p1 := dualProgram p0
  let p2 := dualProgram p1
  let p3 := dualProgram p2
  let programs := #[p0,p1,p2,p3]
  let out ← IO.getStdout
  for i in [start:stop] do
    let leaf := leaves[i]!
    let before ← IO.monoMsNow
    match replayLeaf programs leaf with
    | .error message => throw (IO.userError s!"line {leaf.line}: {message}")
    | .ok lower =>
      let after ← IO.monoMsNow
      let recorded : ℚ := (Int.floor (lower * 2 ^ 80) : ℚ) / 2 ^ 80
      out.putStrLn s!"line={leaf.line} kind={leaf.kind} lower={recorded} ms={after-before}"
      out.flush
      unless recorded > (1/10000000000 : ℚ) do
        throw (IO.userError s!"line {leaf.line}: fixed numerical leaf did not pass")
  out.putStrLn s!"PASS_FIXED_NUMERICAL_LEAVES count={stop-start}"

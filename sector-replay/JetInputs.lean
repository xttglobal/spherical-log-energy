/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import JetRange

namespace SectorJet
open Smale7 Smale7.C07 LeanCert.Core LeanCert.Engine

/-- Keep the small archived arrays available for indexed reads throughout kernel reduction. -/
structure Reader (a : Array IntervalDyadic) (size : ℕ) where
  read : ℕ → IntervalDyadic
  length : a.size = size
  correct : ∀ i, arrayEnv a i = read i

def Reader.direct (a : Array IntervalDyadic) {size : ℕ} (h : a.size = size) : Reader a size :=
  ⟨arrayEnv a,h,fun _ => rfl⟩

def Reader.append {a b : Array IntervalDyadic} {n m : ℕ} (x : Reader a n) (y : Reader b m) :
    Reader (a++b) (n+m) where
  read i := if i < n then x.read i else y.read (i-n)
  length := by rw [Array.size_append,x.length,y.length]
  correct i := by
    have hs := x.length
    subst n
    by_cases h : i < a.size
    · simpa [arrayEnv, Array.getElem?_append,h] using x.correct i
    · simpa [arrayEnv, Array.getElem?_append,h] using y.correct (i-a.size)

private def reader0 := Reader.direct inputPart0 (size := 100) rfl
private def reader1 := Reader.direct inputPart1 (size := 100) rfl
private def reader2 := Reader.direct inputPart2 (size := 100) rfl
private def reader3 := Reader.direct inputPart3 (size := 100) rfl
private def reader4 := Reader.direct inputPart4 (size := 100) rfl
private def reader5 := Reader.direct inputPart5 (size := 100) rfl
private def reader6 := Reader.direct inputPart6 (size := 100) rfl
private def reader7 := Reader.direct inputPart7 (size := 100) rfl
private def reader8 := Reader.direct inputPart8 (size := 100) rfl
private def reader9 := Reader.direct inputPart9 (size := 100) rfl
private def reader10 := Reader.direct inputPart10 (size := 100) rfl
private def reader11 := Reader.direct inputPart11 (size := 100) rfl
private def reader12 := Reader.direct inputPart12 (size := 100) rfl
private def reader13 := Reader.direct inputPart13 (size := 100) rfl
private def reader14 := Reader.direct inputPart14 (size := 100) rfl
private def reader15 := Reader.direct inputPart15 (size := 100) rfl
private def reader16 := Reader.direct inputPart16 (size := 100) rfl
private def reader17 := Reader.direct inputPart17 (size := 100) rfl
private def reader18 := Reader.direct inputPart18 (size := 100) rfl
private def reader19 := Reader.direct inputPart19 (size := 100) rfl
private def reader20 := Reader.direct inputPart20 (size := 100) rfl
private def reader21 := Reader.direct inputPart21 (size := 100) rfl
private def reader22 := Reader.direct inputPart22 (size := 100) rfl
private def reader23 := Reader.direct inputPart23 (size := 100) rfl
private def reader24 := Reader.direct inputPart24 (size := 100) rfl
private def reader25 := Reader.direct inputPart25 (size := 38) rfl

def constantReader : Reader constantInputs 2538 := (((((((((((((((((((((((((reader0.append reader1).append reader2).append reader3).append reader4).append reader5).append reader6).append reader7).append reader8).append reader9).append reader10).append reader11).append reader12).append reader13).append reader14).append reader15).append reader16).append reader17).append reader18).append reader19).append reader20).append reader21).append reader22).append reader23).append reader24).append reader25)

def leafReader (leaf : NumericLeaf) (centre : Bool) (i : ℕ) :=
  if h : i < 3 then
    let j : Fin 3 := ⟨i,h⟩
    if centre then interval (leaf.centre j) (leaf.centre j) else interval (leaf.lo j) (leaf.hi j)
  else constantReader.read (i-3)

theorem leafReader_agrees (leaf : NumericLeaf) (centre : Bool) :
    agrees (leafReader leaf centre) (leafInput leaf centre) := by
  intro i _
  rw [leafInput,arrayEnv_ofFn_append]
  by_cases hi : i < 3
  · simp [leafReader,hi]
  · simpa [leafReader,hi] using constantReader.correct (i-3)

end SectorJet

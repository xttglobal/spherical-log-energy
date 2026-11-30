/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import JetBlock

namespace SectorJet
open Smale7 Smale7.C07 LeanCert.Core LeanCert.Engine

def fixedBox (l u : ℤ) : IntervalDyadic :=
  if h : l ≤ u then
    ⟨⟨l,-100⟩,⟨u,-100⟩,by
      change (l:ℚ) / (LeanCert.Core.Dyadic.pow2Nat 100 : ℕ) ≤
        (u:ℚ) / (LeanCert.Core.Dyadic.pow2Nat 100 : ℕ)
      exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)⟩
  else default

def rawBox (l e u f : ℤ) : IntervalDyadic :=
  let a : LeanCert.Core.Dyadic := ⟨l,e⟩
  let b : LeanCert.Core.Dyadic := ⟨u,f⟩
  if h : a.toRat ≤ b.toRat then ⟨a,b,h⟩ else default

def seedInput (get : ℕ → IntervalDyadic) (ds : Array ℕ) (i : ℕ) : IntervalDyadic :=
  let n := 2^ds.size
  if i%n = 0 then get (i/n)
  else
    let s := (List.range ds.size).any fun j =>
      i%n == 2^(ds.size-1-j) && i/n == ds[j]!
    IntervalDyadic.singleton (LeanCert.Core.Dyadic.ofInt (if s then 1 else 0))

theorem seed_agrees (a : Array IntervalDyadic) (ds : Array ℕ)
    (get : ℕ → IntervalDyadic) (hg : agrees get a) :
    agrees (seedInput get ds) (derivativeInput a ds) := by
  intro i hi
  rw [derivativeInput_size] at hi
  have hpos : 0 < 2^ds.size := pow_pos (by decide) _
  have hq := (Nat.div_lt_iff_lt_mul hpos).mpr ((Nat.mul_comm _ _ ▸ hi) : i < a.size * 2^ds.size)
  simp only [derivativeInput,arrayEnv,Array.getElem?_ofFn,hi,↓reduceDIte,
    Option.getD_some,seedInput]
  split <;> first | exact hg _ hq | rfl

def rangeOK (f : ℕ → Bool) (start stop : ℕ) := ∀ i, start ≤ i → i < stop → f i = true

def checkRange (f : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => f start && checkRange f (start+1) n

theorem checkedRange {f : ℕ → Bool} {a n : ℕ} (h : checkRange f a n = true) :
    rangeOK f a (a+n) := by
  induction n generalizing a with
  | zero => intro i hl hu; omega
  | succ n ih =>
    obtain ⟨hh,ht⟩ := Bool.and_eq_true_iff.mp h
    intro i hl hu
    by_cases he : i = a
    · simpa only [he] using hh
    · exact ih ht i (by omega) (by omega)

theorem joinRange {f : ℕ → Bool} {a b c : ℕ} (left : rangeOK f a b)
    (right : rangeOK f b c) : rangeOK f a c := by
  intro i hl hu
  by_cases h : i < b
  · exact left i hl h
  · exact right i (by omega) hu

end SectorJet

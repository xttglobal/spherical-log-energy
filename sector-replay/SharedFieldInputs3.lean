/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SharedFieldRules3
open Smale7 Smale7.C07 LeanCert.Core LeanCert.Engine SectorJet

set_option maxHeartbeats 0
set_option maxRecDepth 32768

namespace SectorJet.Fields3
def seedField (get : ℕ → IntervalDyadic) (r f : ℕ) : IntervalDyadic :=
  if f=0 then get r else IntervalDyadic.singleton (LeanCert.Core.Dyadic.ofInt (if r<3 ∧ f=r+1 then 1 else 0))
theorem seed000 (get : ℕ → IntervalDyadic) (i : ℕ) :
    view000 (seedField get) i = seedInput get #[0,0,0] i := by
  by_cases hi : i/8<3
  · have bound : i<24 := by omega
    interval_cases i <;> rfl
  · let ds : Array ℕ := #[0,0,0]
    have hn : (List.range ds.size).any (fun j => i%8 == 2^(ds.size-1-j) && i/8 == ds[j]!) = false := by
      apply List.any_eq_false.mpr
      intro j hj
      have hj' : j<3 := List.mem_range.mp hj
      have less : ds[j]!<3 := by interval_cases j <;> decide
      have ne : i/8 ≠ ds[j]! := by omega
      simp [ne]
    change seedField get (i/8) (slots000 (i%8)) = if i%8=0 then get (i/8) else
      IntervalDyadic.singleton (LeanCert.Core.Dyadic.ofInt (if
        (List.range ds.size).any (fun j => i%8 == 2^(ds.size-1-j) && i/8 == ds[j]!) then 1 else 0))
    rw [hn]
    have hk : i%8 < 8 := Nat.mod_lt _ (by decide)
    generalize he : i%8 = k at hk ⊢
    interval_cases k <;>
      simp [slots000,seedField,hi]
theorem seed001 (get : ℕ → IntervalDyadic) (i : ℕ) :
    view001 (seedField get) i = seedInput get #[0,0,1] i := by
  by_cases hi : i/8<3
  · have bound : i<24 := by omega
    interval_cases i <;> rfl
  · let ds : Array ℕ := #[0,0,1]
    have hn : (List.range ds.size).any (fun j => i%8 == 2^(ds.size-1-j) && i/8 == ds[j]!) = false := by
      apply List.any_eq_false.mpr
      intro j hj
      have hj' : j<3 := List.mem_range.mp hj
      have less : ds[j]!<3 := by interval_cases j <;> decide
      have ne : i/8 ≠ ds[j]! := by omega
      simp [ne]
    change seedField get (i/8) (slots001 (i%8)) = if i%8=0 then get (i/8) else
      IntervalDyadic.singleton (LeanCert.Core.Dyadic.ofInt (if
        (List.range ds.size).any (fun j => i%8 == 2^(ds.size-1-j) && i/8 == ds[j]!) then 1 else 0))
    rw [hn]
    have hk : i%8 < 8 := Nat.mod_lt _ (by decide)
    generalize he : i%8 = k at hk ⊢
    interval_cases k <;>
      simp [slots001,seedField,hi]
theorem seed002 (get : ℕ → IntervalDyadic) (i : ℕ) :
    view002 (seedField get) i = seedInput get #[0,0,2] i := by
  by_cases hi : i/8<3
  · have bound : i<24 := by omega
    interval_cases i <;> rfl
  · let ds : Array ℕ := #[0,0,2]
    have hn : (List.range ds.size).any (fun j => i%8 == 2^(ds.size-1-j) && i/8 == ds[j]!) = false := by
      apply List.any_eq_false.mpr
      intro j hj
      have hj' : j<3 := List.mem_range.mp hj
      have less : ds[j]!<3 := by interval_cases j <;> decide
      have ne : i/8 ≠ ds[j]! := by omega
      simp [ne]
    change seedField get (i/8) (slots002 (i%8)) = if i%8=0 then get (i/8) else
      IntervalDyadic.singleton (LeanCert.Core.Dyadic.ofInt (if
        (List.range ds.size).any (fun j => i%8 == 2^(ds.size-1-j) && i/8 == ds[j]!) then 1 else 0))
    rw [hn]
    have hk : i%8 < 8 := Nat.mod_lt _ (by decide)
    generalize he : i%8 = k at hk ⊢
    interval_cases k <;>
      simp [slots002,seedField,hi]
theorem seed011 (get : ℕ → IntervalDyadic) (i : ℕ) :
    view011 (seedField get) i = seedInput get #[0,1,1] i := by
  by_cases hi : i/8<3
  · have bound : i<24 := by omega
    interval_cases i <;> rfl
  · let ds : Array ℕ := #[0,1,1]
    have hn : (List.range ds.size).any (fun j => i%8 == 2^(ds.size-1-j) && i/8 == ds[j]!) = false := by
      apply List.any_eq_false.mpr
      intro j hj
      have hj' : j<3 := List.mem_range.mp hj
      have less : ds[j]!<3 := by interval_cases j <;> decide
      have ne : i/8 ≠ ds[j]! := by omega
      simp [ne]
    change seedField get (i/8) (slots011 (i%8)) = if i%8=0 then get (i/8) else
      IntervalDyadic.singleton (LeanCert.Core.Dyadic.ofInt (if
        (List.range ds.size).any (fun j => i%8 == 2^(ds.size-1-j) && i/8 == ds[j]!) then 1 else 0))
    rw [hn]
    have hk : i%8 < 8 := Nat.mod_lt _ (by decide)
    generalize he : i%8 = k at hk ⊢
    interval_cases k <;>
      simp [slots011,seedField,hi]
theorem seed012 (get : ℕ → IntervalDyadic) (i : ℕ) :
    view012 (seedField get) i = seedInput get #[0,1,2] i := by
  by_cases hi : i/8<3
  · have bound : i<24 := by omega
    interval_cases i <;> rfl
  · let ds : Array ℕ := #[0,1,2]
    have hn : (List.range ds.size).any (fun j => i%8 == 2^(ds.size-1-j) && i/8 == ds[j]!) = false := by
      apply List.any_eq_false.mpr
      intro j hj
      have hj' : j<3 := List.mem_range.mp hj
      have less : ds[j]!<3 := by interval_cases j <;> decide
      have ne : i/8 ≠ ds[j]! := by omega
      simp [ne]
    change seedField get (i/8) (slots012 (i%8)) = if i%8=0 then get (i/8) else
      IntervalDyadic.singleton (LeanCert.Core.Dyadic.ofInt (if
        (List.range ds.size).any (fun j => i%8 == 2^(ds.size-1-j) && i/8 == ds[j]!) then 1 else 0))
    rw [hn]
    have hk : i%8 < 8 := Nat.mod_lt _ (by decide)
    generalize he : i%8 = k at hk ⊢
    interval_cases k <;>
      simp [slots012,seedField,hi]
theorem seed022 (get : ℕ → IntervalDyadic) (i : ℕ) :
    view022 (seedField get) i = seedInput get #[0,2,2] i := by
  by_cases hi : i/8<3
  · have bound : i<24 := by omega
    interval_cases i <;> rfl
  · let ds : Array ℕ := #[0,2,2]
    have hn : (List.range ds.size).any (fun j => i%8 == 2^(ds.size-1-j) && i/8 == ds[j]!) = false := by
      apply List.any_eq_false.mpr
      intro j hj
      have hj' : j<3 := List.mem_range.mp hj
      have less : ds[j]!<3 := by interval_cases j <;> decide
      have ne : i/8 ≠ ds[j]! := by omega
      simp [ne]
    change seedField get (i/8) (slots022 (i%8)) = if i%8=0 then get (i/8) else
      IntervalDyadic.singleton (LeanCert.Core.Dyadic.ofInt (if
        (List.range ds.size).any (fun j => i%8 == 2^(ds.size-1-j) && i/8 == ds[j]!) then 1 else 0))
    rw [hn]
    have hk : i%8 < 8 := Nat.mod_lt _ (by decide)
    generalize he : i%8 = k at hk ⊢
    interval_cases k <;>
      simp [slots022,seedField,hi]
theorem seed111 (get : ℕ → IntervalDyadic) (i : ℕ) :
    view111 (seedField get) i = seedInput get #[1,1,1] i := by
  by_cases hi : i/8<3
  · have bound : i<24 := by omega
    interval_cases i <;> rfl
  · let ds : Array ℕ := #[1,1,1]
    have hn : (List.range ds.size).any (fun j => i%8 == 2^(ds.size-1-j) && i/8 == ds[j]!) = false := by
      apply List.any_eq_false.mpr
      intro j hj
      have hj' : j<3 := List.mem_range.mp hj
      have less : ds[j]!<3 := by interval_cases j <;> decide
      have ne : i/8 ≠ ds[j]! := by omega
      simp [ne]
    change seedField get (i/8) (slots111 (i%8)) = if i%8=0 then get (i/8) else
      IntervalDyadic.singleton (LeanCert.Core.Dyadic.ofInt (if
        (List.range ds.size).any (fun j => i%8 == 2^(ds.size-1-j) && i/8 == ds[j]!) then 1 else 0))
    rw [hn]
    have hk : i%8 < 8 := Nat.mod_lt _ (by decide)
    generalize he : i%8 = k at hk ⊢
    interval_cases k <;>
      simp [slots111,seedField,hi]
theorem seed112 (get : ℕ → IntervalDyadic) (i : ℕ) :
    view112 (seedField get) i = seedInput get #[1,1,2] i := by
  by_cases hi : i/8<3
  · have bound : i<24 := by omega
    interval_cases i <;> rfl
  · let ds : Array ℕ := #[1,1,2]
    have hn : (List.range ds.size).any (fun j => i%8 == 2^(ds.size-1-j) && i/8 == ds[j]!) = false := by
      apply List.any_eq_false.mpr
      intro j hj
      have hj' : j<3 := List.mem_range.mp hj
      have less : ds[j]!<3 := by interval_cases j <;> decide
      have ne : i/8 ≠ ds[j]! := by omega
      simp [ne]
    change seedField get (i/8) (slots112 (i%8)) = if i%8=0 then get (i/8) else
      IntervalDyadic.singleton (LeanCert.Core.Dyadic.ofInt (if
        (List.range ds.size).any (fun j => i%8 == 2^(ds.size-1-j) && i/8 == ds[j]!) then 1 else 0))
    rw [hn]
    have hk : i%8 < 8 := Nat.mod_lt _ (by decide)
    generalize he : i%8 = k at hk ⊢
    interval_cases k <;>
      simp [slots112,seedField,hi]
theorem seed122 (get : ℕ → IntervalDyadic) (i : ℕ) :
    view122 (seedField get) i = seedInput get #[1,2,2] i := by
  by_cases hi : i/8<3
  · have bound : i<24 := by omega
    interval_cases i <;> rfl
  · let ds : Array ℕ := #[1,2,2]
    have hn : (List.range ds.size).any (fun j => i%8 == 2^(ds.size-1-j) && i/8 == ds[j]!) = false := by
      apply List.any_eq_false.mpr
      intro j hj
      have hj' : j<3 := List.mem_range.mp hj
      have less : ds[j]!<3 := by interval_cases j <;> decide
      have ne : i/8 ≠ ds[j]! := by omega
      simp [ne]
    change seedField get (i/8) (slots122 (i%8)) = if i%8=0 then get (i/8) else
      IntervalDyadic.singleton (LeanCert.Core.Dyadic.ofInt (if
        (List.range ds.size).any (fun j => i%8 == 2^(ds.size-1-j) && i/8 == ds[j]!) then 1 else 0))
    rw [hn]
    have hk : i%8 < 8 := Nat.mod_lt _ (by decide)
    generalize he : i%8 = k at hk ⊢
    interval_cases k <;>
      simp [slots122,seedField,hi]
theorem seed222 (get : ℕ → IntervalDyadic) (i : ℕ) :
    view222 (seedField get) i = seedInput get #[2,2,2] i := by
  by_cases hi : i/8<3
  · have bound : i<24 := by omega
    interval_cases i <;> rfl
  · let ds : Array ℕ := #[2,2,2]
    have hn : (List.range ds.size).any (fun j => i%8 == 2^(ds.size-1-j) && i/8 == ds[j]!) = false := by
      apply List.any_eq_false.mpr
      intro j hj
      have hj' : j<3 := List.mem_range.mp hj
      have less : ds[j]!<3 := by interval_cases j <;> decide
      have ne : i/8 ≠ ds[j]! := by omega
      simp [ne]
    change seedField get (i/8) (slots222 (i%8)) = if i%8=0 then get (i/8) else
      IntervalDyadic.singleton (LeanCert.Core.Dyadic.ofInt (if
        (List.range ds.size).any (fun j => i%8 == 2^(ds.size-1-j) && i/8 == ds[j]!) then 1 else 0))
    rw [hn]
    have hk : i%8 < 8 := Nat.mod_lt _ (by decide)
    generalize he : i%8 = k at hk ⊢
    interval_cases k <;>
      simp [slots222,seedField,hi]
end SectorJet.Fields3

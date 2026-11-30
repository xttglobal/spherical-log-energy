/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SharedFieldRules2
open Smale7 Smale7.C07 LeanCert.Core LeanCert.Engine SectorJet

set_option maxHeartbeats 0
set_option maxRecDepth 32768

namespace SectorJet.Fields2
def seedField (get : ℕ → IntervalDyadic) (r f : ℕ) : IntervalDyadic :=
  if f=0 then get r else IntervalDyadic.singleton (LeanCert.Core.Dyadic.ofInt (if r<3 ∧ f=r+1 then 1 else 0))
theorem seed00 (get : ℕ → IntervalDyadic) (i : ℕ) :
    view00 (seedField get) i = seedInput get #[0,0] i := by
  by_cases hi : i/4<3
  · have bound : i<12 := by omega
    interval_cases i <;> rfl
  · let ds : Array ℕ := #[0,0]
    have hn : (List.range ds.size).any (fun j => i%4 == 2^(ds.size-1-j) && i/4 == ds[j]!) = false := by
      apply List.any_eq_false.mpr
      intro j hj
      have hj' : j<2 := List.mem_range.mp hj
      have less : ds[j]!<3 := by interval_cases j <;> decide
      have ne : i/4 ≠ ds[j]! := by omega
      simp [ne]
    change seedField get (i/4) (slots00 (i%4)) = if i%4=0 then get (i/4) else
      IntervalDyadic.singleton (LeanCert.Core.Dyadic.ofInt (if
        (List.range ds.size).any (fun j => i%4 == 2^(ds.size-1-j) && i/4 == ds[j]!) then 1 else 0))
    rw [hn]
    have hk : i%4 < 4 := Nat.mod_lt _ (by decide)
    generalize he : i%4 = k at hk ⊢
    interval_cases k <;>
      simp [slots00,seedField,hi]
theorem seed11 (get : ℕ → IntervalDyadic) (i : ℕ) :
    view11 (seedField get) i = seedInput get #[1,1] i := by
  by_cases hi : i/4<3
  · have bound : i<12 := by omega
    interval_cases i <;> rfl
  · let ds : Array ℕ := #[1,1]
    have hn : (List.range ds.size).any (fun j => i%4 == 2^(ds.size-1-j) && i/4 == ds[j]!) = false := by
      apply List.any_eq_false.mpr
      intro j hj
      have hj' : j<2 := List.mem_range.mp hj
      have less : ds[j]!<3 := by interval_cases j <;> decide
      have ne : i/4 ≠ ds[j]! := by omega
      simp [ne]
    change seedField get (i/4) (slots11 (i%4)) = if i%4=0 then get (i/4) else
      IntervalDyadic.singleton (LeanCert.Core.Dyadic.ofInt (if
        (List.range ds.size).any (fun j => i%4 == 2^(ds.size-1-j) && i/4 == ds[j]!) then 1 else 0))
    rw [hn]
    have hk : i%4 < 4 := Nat.mod_lt _ (by decide)
    generalize he : i%4 = k at hk ⊢
    interval_cases k <;>
      simp [slots11,seedField,hi]
theorem seed22 (get : ℕ → IntervalDyadic) (i : ℕ) :
    view22 (seedField get) i = seedInput get #[2,2] i := by
  by_cases hi : i/4<3
  · have bound : i<12 := by omega
    interval_cases i <;> rfl
  · let ds : Array ℕ := #[2,2]
    have hn : (List.range ds.size).any (fun j => i%4 == 2^(ds.size-1-j) && i/4 == ds[j]!) = false := by
      apply List.any_eq_false.mpr
      intro j hj
      have hj' : j<2 := List.mem_range.mp hj
      have less : ds[j]!<3 := by interval_cases j <;> decide
      have ne : i/4 ≠ ds[j]! := by omega
      simp [ne]
    change seedField get (i/4) (slots22 (i%4)) = if i%4=0 then get (i/4) else
      IntervalDyadic.singleton (LeanCert.Core.Dyadic.ofInt (if
        (List.range ds.size).any (fun j => i%4 == 2^(ds.size-1-j) && i/4 == ds[j]!) then 1 else 0))
    rw [hn]
    have hk : i%4 < 4 := Nat.mod_lt _ (by decide)
    generalize he : i%4 = k at hk ⊢
    interval_cases k <;>
      simp [slots22,seedField,hi]
theorem seed01 (get : ℕ → IntervalDyadic) (i : ℕ) :
    view01 (seedField get) i = seedInput get #[0,1] i := by
  by_cases hi : i/4<3
  · have bound : i<12 := by omega
    interval_cases i <;> rfl
  · let ds : Array ℕ := #[0,1]
    have hn : (List.range ds.size).any (fun j => i%4 == 2^(ds.size-1-j) && i/4 == ds[j]!) = false := by
      apply List.any_eq_false.mpr
      intro j hj
      have hj' : j<2 := List.mem_range.mp hj
      have less : ds[j]!<3 := by interval_cases j <;> decide
      have ne : i/4 ≠ ds[j]! := by omega
      simp [ne]
    change seedField get (i/4) (slots01 (i%4)) = if i%4=0 then get (i/4) else
      IntervalDyadic.singleton (LeanCert.Core.Dyadic.ofInt (if
        (List.range ds.size).any (fun j => i%4 == 2^(ds.size-1-j) && i/4 == ds[j]!) then 1 else 0))
    rw [hn]
    have hk : i%4 < 4 := Nat.mod_lt _ (by decide)
    generalize he : i%4 = k at hk ⊢
    interval_cases k <;>
      simp [slots01,seedField,hi]
theorem seed02 (get : ℕ → IntervalDyadic) (i : ℕ) :
    view02 (seedField get) i = seedInput get #[0,2] i := by
  by_cases hi : i/4<3
  · have bound : i<12 := by omega
    interval_cases i <;> rfl
  · let ds : Array ℕ := #[0,2]
    have hn : (List.range ds.size).any (fun j => i%4 == 2^(ds.size-1-j) && i/4 == ds[j]!) = false := by
      apply List.any_eq_false.mpr
      intro j hj
      have hj' : j<2 := List.mem_range.mp hj
      have less : ds[j]!<3 := by interval_cases j <;> decide
      have ne : i/4 ≠ ds[j]! := by omega
      simp [ne]
    change seedField get (i/4) (slots02 (i%4)) = if i%4=0 then get (i/4) else
      IntervalDyadic.singleton (LeanCert.Core.Dyadic.ofInt (if
        (List.range ds.size).any (fun j => i%4 == 2^(ds.size-1-j) && i/4 == ds[j]!) then 1 else 0))
    rw [hn]
    have hk : i%4 < 4 := Nat.mod_lt _ (by decide)
    generalize he : i%4 = k at hk ⊢
    interval_cases k <;>
      simp [slots02,seedField,hi]
theorem seed12 (get : ℕ → IntervalDyadic) (i : ℕ) :
    view12 (seedField get) i = seedInput get #[1,2] i := by
  by_cases hi : i/4<3
  · have bound : i<12 := by omega
    interval_cases i <;> rfl
  · let ds : Array ℕ := #[1,2]
    have hn : (List.range ds.size).any (fun j => i%4 == 2^(ds.size-1-j) && i/4 == ds[j]!) = false := by
      apply List.any_eq_false.mpr
      intro j hj
      have hj' : j<2 := List.mem_range.mp hj
      have less : ds[j]!<3 := by interval_cases j <;> decide
      have ne : i/4 ≠ ds[j]! := by omega
      simp [ne]
    change seedField get (i/4) (slots12 (i%4)) = if i%4=0 then get (i/4) else
      IntervalDyadic.singleton (LeanCert.Core.Dyadic.ofInt (if
        (List.range ds.size).any (fun j => i%4 == 2^(ds.size-1-j) && i/4 == ds[j]!) then 1 else 0))
    rw [hn]
    have hk : i%4 < 4 := Nat.mod_lt _ (by decide)
    generalize he : i%4 = k at hk ⊢
    interval_cases k <;>
      simp [slots12,seedField,hi]
end SectorJet.Fields2

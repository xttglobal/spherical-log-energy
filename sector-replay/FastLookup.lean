/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FastSlabs

namespace Smale7.Fast
open Smale7.C07 SphericalLogEnergy.Sector LeafTrace

def allOps (g : ℕ → Instruction → Bool) (k : ℕ) : Program → Bool
  | [] => true
  | s::p => g k s && allOps g (k+1) p

def window (g : ℕ → Bool) (a : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => g a && window g (a+1) n

def Covers (g : ℕ → Bool) (a b : ℕ) := ∀ i, a ≤ i → i<b → g i = true

theorem window_ok {g : ℕ → Bool} {a n : ℕ} (h : window g a n = true) : Covers g a (a+n) := by
  induction n generalizing a with
  | zero => intro i hl hu; omega
  | succ n ih =>
    obtain ⟨hh,ht⟩ := Bool.and_eq_true_iff.mp h
    intro i hl hu
    by_cases he : i=a
    · simpa only [he] using hh
    · exact ih ht i (by omega) (by omega)

theorem joinWindows {g : ℕ → Bool} {a b c : ℕ} (p : Covers g a b) (q : Covers g b c) : Covers g a c := by
  intro i hl hu
  by_cases h : i<b
  · exact p _ hl h
  · exact q _ (by omega) hu

theorem allOps_of_reads (g : ℕ → Instruction → Bool) (p : Program) (a : ℕ)
    (h : Covers (fun j => g j (gateAt p a j)) a (a+p.length)) : allOps g a p = true := by
  induction p generalizing a with
  | nil => rfl
  | cons s p ih =>
    have head := h a le_rfl (by simp)
    simp only [gateAt,Nat.sub_self,List.getElem?_cons_zero,Option.getD_some] at head
    apply Bool.and_eq_true_iff.mpr
    refine ⟨head,ih (a+1) ?_⟩
    intro j hl hu
    have hh := h j (by omega) (by simp only [List.length_cons]; omega)
    have hs : j-a = (j-(a+1))+1 := by omega
    simpa only [gateAt,hs,List.getElem?_cons_succ] using hh

theorem allOps_of_lookup (g : ℕ → Instruction → Bool) {a b : ℕ}
    (p : ProgramBlock a b) (look : GateLookup p)
    (h : Covers (fun j => g j (look.read j)) a b) : allOps g a p.code = true := by
  apply allOps_of_reads
  intro i hl hu
  rw [p.next_eq] at hu
  change g i (gateAt p.code a i) = true
  rw [look.correct i hl hu]
  exact h i hl hu

theorem fixedLookup (B : ℕ → LeafTrace.Box)
    (h : Covers (fun j => FixedTrace.gate (fun k => (B k).bounds) j (weightedLookup.read j)) 69 1258) :
    FixedTrace.check (fun k => (B k).bounds) 69 weightedNode.code = true := by
  have he (p : Program) (j : ℕ) : FixedTrace.check (fun k => (B k).bounds) j p =
      allOps (FixedTrace.gate (fun k => (B k).bounds)) j p := by
    induction p generalizing j with
    | nil => rfl
    | cons s p ih => simp only [FixedTrace.check,allOps,ih]
  rw [he]
  exact allOps_of_lookup _ weightedNode weightedLookup h

theorem quickLookup (B : ℕ → LeafTrace.Box)
    (h : Covers (fun j => Quick.gate B j (weightedLookup.read j)) 69 1258) :
    Quick.check B 69 weightedNode.code = true := by
  have he (p : Program) (j : ℕ) : Quick.check B j p = allOps (Quick.gate B) j p := by
    induction p generalizing j with
    | nil => rfl
    | cons s p ih => simp only [Quick.check,allOps,ih]
  rw [he]
  exact allOps_of_lookup _ weightedNode weightedLookup h

theorem slabLookup (B : ℕ → LeafTrace.Box)
    (h : Covers (fun j => j == 124 || FixedTrace.gate (fun k => (B k).bounds) j (weightedLookup.read j)) 69 1258) :
    slabCheck (fun k => (B k).bounds) 124 69 weightedNode.code = true := by
  have he (p : Program) (j : ℕ) : slabCheck (fun k => (B k).bounds) 124 j p =
      allOps (fun k s => k == 124 || FixedTrace.gate (fun l => (B l).bounds) k s) j p := by
    induction p generalizing j with
    | nil => rfl
    | cons s p ih => simp only [slabCheck,allOps,ih]
  rw [he]
  exact allOps_of_lookup _ weightedNode weightedLookup h

theorem prefixLookup (B : ℕ → LeafTrace.Box)
    (h : Covers (fun j => Quick.gate B j (weightedLookup.read j)) 69 125) :
    Quick.check B 69 radiusPrefix.code = true := by
  have he (p : Program) (j : ℕ) : Quick.check B j p = allOps (Quick.gate B) j p := by
    induction p generalizing j with
    | nil => rfl
    | cons s p ih => simp only [Quick.check,allOps,ih]
  rw [he]
  apply allOps_of_reads
  intro i hl hu
  rw [radiusPrefix.next_eq] at hu
  change Quick.gate B i (gateAt (weightedNode.code.take 56) 69 i) = true
  have hg : gateAt (weightedNode.code.take 56) 69 i = gateAt weightedNode.code 69 i := by
    unfold gateAt
    rw [List.getElem?_take_of_lt (show i-69<56 by omega)]
  rw [hg,weightedLookup.correct i hl (by omega)]
  exact h i hl hu

end Smale7.Fast

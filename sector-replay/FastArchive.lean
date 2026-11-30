/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ArchivedPartition

namespace Smale7.Fast
open SphericalLogEnergy.Sector

/-- Every occurrence of the requested line must have the certified rectangle. -/
def matchesBox (row : ℕ) (box : Box) : Tree → Bool
  | .numeric n b => n != row || decide (b = box)
  | .excluded | .localRef => true
  | .split _ _ l r => matchesBox row box l && matchesBox row box r

theorem box_of_match {tree : Tree} {row : ℕ} {candidate box : Box}
    (hc : matchesBox row box tree = true) (h : tree.HasNumeric row candidate) : candidate = box := by
  induction h with
  | here => simpa [matchesBox] using hc
  | left h ih => exact ih (Bool.and_eq_true_iff.mp hc).1
  | right h ih => exact ih (Bool.and_eq_true_iff.mp hc).2

def subbox (small large : Box) : Bool := decide (large.dl ≤ small.dl ∧ small.dh ≤ large.dh ∧
    large.ml ≤ small.ml ∧ small.mh ≤ large.mh ∧ large.wl ≤ small.wl ∧ small.wh ≤ large.wh)

theorem subbox_mem {small large : Box} (hc : subbox small large = true) {d m w : ℝ}
    (hx : small.Contains d m w) : large.Contains d m w := by
  obtain ⟨a,b,c,e,f,g⟩ := of_decide_eq_true hc
  obtain ⟨dl,dh,ml,mh,wl,wh⟩ := hx
  exact ⟨(by exact_mod_cast a : (large.dl:ℝ) ≤ small.dl).trans dl,
    dh.trans (by exact_mod_cast b), (by exact_mod_cast c : (large.ml:ℝ) ≤ small.ml).trans ml,
    mh.trans (by exact_mod_cast e), (by exact_mod_cast f : (large.wl:ℝ) ≤ small.wl).trans wl,
    wh.trans (by exact_mod_cast g)⟩

/-- One pass through the partition checks that every selected line lies in
a rectangle with a single certified physical-action bound. -/
def matchesRegion (select : ℕ → Bool) (region : Box) : Tree → Bool
  | .numeric n b => !select n || subbox b region
  | .excluded | .localRef => true
  | .split _ _ l r => matchesRegion select region l && matchesRegion select region r

theorem region_of_match {select : ℕ → Bool} {tree : Tree} {row : ℕ} {b region : Box}
    (hc : matchesRegion select region tree = true) (h : tree.HasNumeric row b)
    (hs : select row = true) : subbox b region = true := by
  induction h with
  | here => simpa only [matchesRegion,hs,Bool.not_true,Bool.false_or] using hc
  | left h ih => exact ih (Bool.and_eq_true_iff.mp hc).1 hs
  | right h ih => exact ih (Bool.and_eq_true_iff.mp hc).2 hs

end Smale7.Fast

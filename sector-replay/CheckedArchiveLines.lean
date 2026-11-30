/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PartialRegions
import FastArchive

namespace Smale7.Fast
open SphericalLogEnergy.Sector

/-- A list of archive lines with a verified routing proof for every entry. -/
structure CheckedArchiveLines where
  region : PartialRegion
  rows : List ℕ
  routed : ∀ n ∈ rows, region.accepts n = true

def CheckedArchiveLines.join (a b : CheckedArchiveLines) : CheckedArchiveLines where
  region := a.region.join b.region
  rows := a.rows ++ b.rows
  routed := by
    intro n hn
    apply Bool.or_eq_true_iff.mpr
    rcases List.mem_append.mp hn with h | h
    · exact Or.inl (a.routed n h)
    · exact Or.inr (b.routed n h)

theorem CheckedArchiveLines.margin (a : CheckedArchiveLines) {n : ℕ} {b : Box}
    (hn : n ∈ a.rows) (hb : Archive.branch1.HasNumeric n b)
    {d m w : ℝ} (hx : b.Contains d m w) :
    (1/10000000000 : ℝ) < latticeModel.finiteAction d m w :=
  a.region.margin (a.routed n hn) hb d m w hx

def numericalLines : Tree → List ℕ
  | .numeric n _ => [n]
  | .excluded | .localRef => []
  | .split _ _ l r => numericalLines l ++ numericalLines r

theorem mem_numericalLines {t : Tree} {n : ℕ} {b : Box} (h : t.HasNumeric n b) :
    n ∈ numericalLines t := by
  induction h with
  | here => simp [numericalLines]
  | left _ ih => exact List.mem_append_left _ ih
  | right _ ih => exact List.mem_append_right _ ih

theorem CheckedArchiveLines.allMargins (a : CheckedArchiveLines)
    (complete : numericalLines Archive.branch1 = a.rows.mergeSort (· ≤ ·))
    {n : ℕ} {b : Box} (hb : Archive.branch1.HasNumeric n b)
    {d m w : ℝ} (hx : b.Contains d m w) :
    (1/10000000000 : ℝ) < latticeModel.finiteAction d m w := by
  apply a.margin _ hb hx
  have h := mem_numericalLines hb
  rw [complete] at h
  simpa using h

end Smale7.Fast

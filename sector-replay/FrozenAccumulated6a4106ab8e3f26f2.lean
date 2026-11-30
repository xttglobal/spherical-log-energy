/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CheckedArchiveLines
import MixedValueCover
import SectorPhysicalEvaluation
import FrozenArchive3485da2e4aaa4c69
namespace Smale7.Fast.Profile.FrozenAccumulated6a4106ab8e3f26f2
open SphericalLogEnergy.Sector Smale7.C07
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def direct : CheckedArchiveLines where
  region := mixedValueRegion
  rows := mixedValueLines
  routed n h := List.all_eq_true.mp mixedRowsChecked n h
private def rows0 : List ℕ := [1399]
private theorem subset0 : rows0.all (fun n => decide (n ∈ FrozenArchive3485da2e4aaa4c69.rows)) = true := by
  decide +kernel
private def replayed0 : CheckedArchiveLines where
  region := FrozenArchive3485da2e4aaa4c69.checkedRegion
  rows := rows0
  routed := by
    intro n hn
    exact List.all_eq_true.mp FrozenArchive3485da2e4aaa4c69.every_row_routed n
      (of_decide_eq_true (List.all_eq_true.mp subset0 n hn))
def partition : CheckedArchiveLines := (.join direct replayed0)
def lines : List ℕ := partition.rows
theorem listedCount : lines.length = 152 := by decide +kernel
theorem physical {n : ℕ} {b : Box} (h : n ∈ lines) (hb : Archive.branch1.HasNumeric n b)
    {d m w : ℝ} (hx : b.Contains d m w) : (1/10000000000 : ℝ) < latticeModel.finiteAction d m w :=
  partition.margin h hb hx
theorem program {n : ℕ} {b : Box} (h : n ∈ lines) (hb : Archive.branch1.HasNumeric n b)
    (x : Parameters3) (hx : b.Contains (x 0) (x 1) (x 2)) :
    (1/10000000000 : ℝ) < runReal sectorProgram 2541
      (sectorEnv (archivedValue physicalCalibrationEnclosures) x) sectorOutput :=
  (physical h hb hx).trans_eq (actual_finite_evaluation x).symm
theorem completeWith
    (rest : ∀ {n : ℕ} {b : Box}, partition.region.accepts n = false → Archive.branch1.HasNumeric n b →
      ∀ d m w : ℝ, b.Contains d m w → (1/10000000000:ℝ) < latticeModel.finiteAction d m w)
    {n : ℕ} {b : Box} (hb : Archive.branch1.HasNumeric n b)
    (d m w : ℝ) (hx : b.Contains d m w) :
    (1/10000000000:ℝ) < latticeModel.finiteAction d m w :=
  partition.region.completeWith rest hb d m w hx
#print axioms physical
#print axioms program
end Smale7.Fast.Profile.FrozenAccumulated6a4106ab8e3f26f2

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PartitionPackets
import SectorPhysicalEvaluation
import FrozenBox1399Piece0
namespace Smale7.Fast.Profile.FrozenArchive3485da2e4aaa4c69
open SphericalLogEnergy.Sector Smale7.C07
set_option maxHeartbeats 0
set_option maxRecDepth 65536
def boxes : Fin 1 → Box := ![⟨(5176993358880955/18014398509481984),(2612303020044721/9007199254740992),(4998995586381251/18014398509481984),(165982275329065/562949953421312),(898257019427881/1125899906842624),(1874623344892969/2251799813685248)⟩]
def pieces : Fin 1 → Box := ![⟨(5176993358880955/18014398509481984),(2612303020044721/9007199254740992),(4998995586381251/18014398509481984),(165982275329065/562949953421312),(898257019427881/1125899906842624),(1874623344892969/2251799813685248)⟩]
def select (n : ℕ) : Option (Fin 1) := (if n < 1399 then none else if n = 1399 then some 0 else none)
def rows : List ℕ := [1399]
theorem route_ok : packetArchiveCheck select boxes Archive.branch1 = true := by decide +kernel
theorem exact_rows : packetArchiveLines select Archive.branch1 = rows := by decide +kernel
theorem every_row_routed : rows.all (fun n => (select n).isSome) = true := by decide +kernel
private theorem piece_ok : ∀ k, BoxMargin (pieces k) := by
  intro k; fin_cases k
  · exact Frozen.FrozenBox1399Piece0.margin
private theorem box_ok : ∀ k, BoxMargin (boxes k) := by
  intro k; fin_cases k
  · apply PartitionPacket.margin (packet := (.piece 0)) (boxes := pieces)
    · decide +kernel
    · exact piece_ok
def checkedRegion : PartialRegion := packetRegion route_ok box_ok
theorem physical {n : ℕ} {b : Box} (h : n ∈ rows) (hb : Archive.branch1.HasNumeric n b)
    {d m w : ℝ} (hx : b.Contains d m w) : (1/10000000000 : ℝ) < latticeModel.finiteAction d m w :=
  checkedRegion.margin (List.all_eq_true.mp every_row_routed n h) hb d m w hx
theorem program {n : ℕ} {b : Box} (h : n ∈ rows) (hb : Archive.branch1.HasNumeric n b)
    (x : Parameters3) (hx : b.Contains (x 0) (x 1) (x 2)) :
    (1/10000000000 : ℝ) < runReal sectorProgram 2541
      (sectorEnv (archivedValue physicalCalibrationEnclosures) x) sectorOutput :=
  (physical h hb hx).trans_eq (actual_finite_evaluation x).symm
#print axioms physical
#print axioms program
end Smale7.Fast.Profile.FrozenArchive3485da2e4aaa4c69

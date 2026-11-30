/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PacketArchive
import PartialRegions

namespace Smale7.Fast.Profile
open SphericalLogEnergy.Sector

def BoxMargin (b : Box) : Prop :=
  ∀ {d m w : ℝ}, b.Contains d m w →
    (1/10000000000 : ℝ) < latticeModel.finiteAction d m w

inductive PartitionPacket (N : ℕ)
  | piece (index : Fin N)
  | split (axis : Axis) (cut : ℚ) (left right : PartitionPacket N)

def PartitionPacket.check {N : ℕ} (boxes : Fin N → Box) :
    PartitionPacket N → Box → Bool
  | .piece k, b => subbox b (boxes k)
  | .split a c l r, b => l.check boxes (b.left a c) && r.check boxes (b.right a c)

theorem PartitionPacket.margin {N : ℕ} {boxes : Fin N → Box}
    {packet : PartitionPacket N} {b : Box}
    (ok : packet.check boxes b = true) (margins : ∀ k, BoxMargin (boxes k)) :
    BoxMargin b := by
  induction packet generalizing b with
  | piece k =>
    intro d m w hx
    exact margins k (subbox_mem ok hx)
  | split a c l r hl hr =>
    intro d m w hx
    rcases split_contains b a c hx with hx | hx
    · exact hl (Bool.and_eq_true_iff.mp ok).1 hx
    · exact hr (Bool.and_eq_true_iff.mp ok).2 hx

def packetRegion {N : ℕ} {boxes : Fin N → Box} {select : ℕ → Option (Fin N)}
    (routed : packetArchiveCheck select boxes Archive.branch1 = true)
    (margins : ∀ k, BoxMargin (boxes k)) : PartialRegion where
  accepts n := (select n).isSome
  margin := by
    intro n b hs hb d m w hx
    cases h : select n with
    | none => simp [h] at hs
    | some k => exact margins k (packetArchive_mem routed hb h hx)

end Smale7.Fast.Profile

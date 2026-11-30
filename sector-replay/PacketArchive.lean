/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FastArchive

namespace Smale7.Fast.Profile
open SphericalLogEnergy.Sector

/-- Check a whole family of differently shaped enclosures in a single pass
through the tagged numeric archive. Each numerical line has at most one owner. -/
def packetArchiveCheck {N : ℕ} (select : ℕ → Option (Fin N)) (boxes : Fin N → Box) :
    Tree → Bool
  | .numeric n b =>
    match select n with
    | none => true
    | some k => subbox b (boxes k)
  | .excluded | .localRef => true
  | .split _ _ l r => packetArchiveCheck select boxes l && packetArchiveCheck select boxes r

def packetArchiveLines {N : ℕ} (select : ℕ → Option (Fin N)) : Tree → List ℕ
  | .numeric n _ => if (select n).isSome then [n] else []
  | .excluded | .localRef => []
  | .split _ _ l r => packetArchiveLines select l ++ packetArchiveLines select r

theorem packetArchive_mem {N : ℕ} {select : ℕ → Option (Fin N)} {boxes : Fin N → Box}
    {t : Tree} (hc : packetArchiveCheck select boxes t = true) {n : ℕ} {b : Box}
    (h : t.HasNumeric n b) {k : Fin N} (hk : select n = some k) {d m w : ℝ}
    (hx : b.Contains d m w) : (boxes k).Contains d m w := by
  refine subbox_mem ?_ hx
  induction h with
  | here => simpa [packetArchiveCheck,hk] using hc
  | left h ih => exact ih (Bool.and_eq_true_iff.mp hc).1 hk hx
  | right h ih => exact ih (Bool.and_eq_true_iff.mp hc).2 hk hx

end Smale7.Fast.Profile

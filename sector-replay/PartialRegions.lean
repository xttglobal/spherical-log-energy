/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ValueCover

namespace Smale7.Fast
open SphericalLogEnergy.Sector

/-- A checked part of the archive, with its finite-action inequality. -/
structure PartialRegion where
  accepts : ℕ → Bool
  margin : ∀ {n : ℕ} {b : Box}, accepts n = true → Archive.branch1.HasNumeric n b →
    ∀ d m w : ℝ, b.Contains d m w → (1/10000000000 : ℝ) < latticeModel.finiteAction d m w

def PartialRegion.join (a b : PartialRegion) : PartialRegion where
  accepts n := a.accepts n || b.accepts n
  margin := by
    intro n box hs hb d m w hx
    cases h : a.accepts n with
    | true => exact a.margin h hb d m w hx
    | false => exact b.margin (by simpa [h] using hs) hb d m w hx

def checkedVRegion : PartialRegion where
  accepts := selectedValueRegion
  margin := by
    intro n box hs hb d m w hx
    exact lt_of_lt_of_le (by norm_num : (1/10000000000:ℝ) < 1/1000000)
      (selectedAction hs hb ![d,m,w] hx)

theorem PartialRegion.completeWith (a : PartialRegion)
    (rest : ∀ {n : ℕ} {b : Box}, a.accepts n = false → Archive.branch1.HasNumeric n b →
      ∀ d m w : ℝ, b.Contains d m w → (1/10000000000:ℝ) < latticeModel.finiteAction d m w)
    {n : ℕ} {b : Box} (hb : Archive.branch1.HasNumeric n b)
    (d m w : ℝ) (hx : b.Contains d m w) :
    (1/10000000000:ℝ) < latticeModel.finiteAction d m w := by
  cases h : a.accepts n with
  | false => exact rest h hb d m w hx
  | true => exact a.margin h hb d m w hx

end Smale7.Fast

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RadialProfiles
import LatticeSector
import LeanCert.Core.IntervalRat.Basic

namespace Smale7.Fast.Profile
open SphericalLogEnergy SphericalLogEnergy.Sector LeanCert.Core

def component (p : Coefficients) : Fin 6 → ℝ :=
  ![p.base, p.width2, p.width4, p.cross, p.tangent, p.tangent2]

/-- Rational data shared across nodes and physical archive boxes. Row 3 of
the jet encloses the third Taylor coefficient on the entire radial interval. -/
structure RadialCell where
  domain : IntervalRat
  center : ℚ
  wide : Fin 6 → IntervalRat
  jet : Fin 4 → Fin 6 → IntervalRat

def RadialCell.Valid (c : RadialCell) : Prop :=
  ∀ (i : Fin 96) (s : ℝ), s ∈ c.domain → ∀ k : Fin 6,
    let v := component (coefficients latticeModel s (Gauss.node i)) k
    let d := s - c.center
    v ∈ c.wide k ∧ ∃ y₀ y₁ y₂ e : ℝ,
      y₀ ∈ c.jet 0 k ∧ y₁ ∈ c.jet 1 k ∧ y₂ ∈ c.jet 2 k ∧ e ∈ c.jet 3 k ∧
      v = y₀ + d*(y₁ + d*(y₂ + d*e))

end Smale7.Fast.Profile

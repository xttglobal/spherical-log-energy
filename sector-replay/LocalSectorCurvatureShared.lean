/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LocalSectorCurvature
import SharedPhysicalHessian

noncomputable section
namespace SectorJet.SharedHessian
open SphericalLogEnergy.Sector Real

theorem local_sector_quadratic {d m w : ℝ} (hb : localBox.Contains d m w) :
    0.0018*((d-inradius)^2+m^2+(w-π/6)^2) ≤ exactMargin d m w :=
  physical_local_quadratic_of_finite_bounds (fun p hp => (four_local_leaves p hp).2) hb

theorem local_sector_nonnegative {d m w : ℝ} (hb : localBox.Contains d m w) :
    0 ≤ exactMargin d m w :=
  le_trans (by positivity) (local_sector_quadratic hb)

end SectorJet.SharedHessian

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LocalSectorCurvatureTransfer
import PhysicalTruncation

noncomputable section
namespace SectorJet
open SphericalLogEnergy.Sector Real

/-- The physical analytic error theorem supplies the directional input to the
local estimate for any certified enclosure of the finite physical Hessian. -/
theorem physical_local_quadratic_of_finite_bounds
    (hf : ∀ p : Smale7.Parameters3,localBox.Contains (p 0) (p 1) (p 2) → LocalFiniteBounds (finiteHessian p))
    {d m w : ℝ} (hb : localBox.Contains d m w) :
    0.0018*((d-inradius)^2+m^2+(w-π/6)^2) ≤ exactMargin d m w :=
  local_quadratic_of_directional_error hf
    (fun {a b c} hp x y z => physical_directional_error (d:=a) (m:=b) (w:=c) hp x y z) hb

end SectorJet

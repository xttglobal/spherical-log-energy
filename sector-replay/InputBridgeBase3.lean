/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InputBridgeBase2
noncomputable section
namespace SphericalLogEnergy.Sector
open LeanCert.Core LeanCert.Engine Smale7 Smale7.C07
theorem mem_rational_box {x : ℝ} {lo hi : ℚ}
    (hl : (lo:ℝ) ≤ x) (hu : x ≤ (hi:ℝ)) : x ∈ interval lo hi := by
  exact Smale7.C07.mem_interval hl hu

end SphericalLogEnergy.Sector

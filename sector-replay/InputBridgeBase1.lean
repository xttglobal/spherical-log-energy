/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InputBridgeBase0
noncomputable section
namespace SphericalLogEnergy.Sector
open LeanCert.Core LeanCert.Engine Smale7 Smale7.C07
theorem mem_default_zero : (0:ℝ) ∈ (default : IntervalDyadic) := by
  change (0:ℝ) ∈ IntervalDyadic.singleton LeanCert.Core.Dyadic.zero
  simpa [LeanCert.Core.Dyadic.zero, LeanCert.Core.Dyadic.toRat] using
    IntervalDyadic.mem_singleton LeanCert.Core.Dyadic.zero

end SphericalLogEnergy.Sector

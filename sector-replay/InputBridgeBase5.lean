/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InputBridgeBase4
noncomputable section
namespace SphericalLogEnergy.Sector
open LeanCert.Core LeanCert.Engine Smale7 Smale7.C07
def validSuffix (h : CalibrationEnclosures) (start : ℕ) (a : Array IntervalDyadic) :=
  ∀ i, archivedValue h (start+i) ∈ arrayEnv a i

end SphericalLogEnergy.Sector

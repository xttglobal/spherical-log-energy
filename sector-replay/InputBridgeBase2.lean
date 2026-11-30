/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InputBridgeBase1
noncomputable section
namespace SphericalLogEnergy.Sector
open LeanCert.Core LeanCert.Engine Smale7 Smale7.C07
def inputBox (j : ℕ) := interval (layoutBounds j).lo (layoutBounds j).hi

end SphericalLogEnergy.Sector

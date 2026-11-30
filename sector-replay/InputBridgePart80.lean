/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InputBridgePart8Data
noncomputable section
namespace SphericalLogEnergy.Sector
open Smale7 Smale7.C07
set_option maxHeartbeats 2500000
set_option maxRecDepth 32768
theorem checks8_0 : ∀ i : Fin 8,matches8 (0+i.val) = true := by decide +kernel
end SphericalLogEnergy.Sector

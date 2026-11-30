/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InputBridgePart16Stage13
noncomputable section
namespace SphericalLogEnergy.Sector
open Smale7 Smale7.C07
set_option maxHeartbeats 2500000
set_option maxRecDepth 32768
theorem rawPart16 (i : Fin 100) :
    inputPart16[i.val]! = interval (boxes16[i.val]!).lo (boxes16[i.val]!).hi := by
  fin_cases i <;> rfl
end SphericalLogEnergy.Sector

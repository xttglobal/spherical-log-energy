/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InputBridgePart18Stage14
noncomputable section
namespace SphericalLogEnergy.Sector
open Smale7 Smale7.C07
set_option maxHeartbeats 2500000
set_option maxRecDepth 32768
theorem part18_layout :
    inputPart18 = Array.ofFn (fun i : Fin 100 => inputBox (1800+i.val)) := by
  have hs : inputPart18.size = 100 := rfl
  apply Array.ext (hs.trans (by simp))
  intro k hk _
  rw [Array.getElem_ofFn]
  have hkc := hs ▸ hk
  rw [← getElem!_pos inputPart18 k hk,rawPart18 ⟨k,hkc⟩]
  obtain ⟨hl,hu⟩ := of_decide_eq_true (matchesAll18 k hkc)
  exact congrArg₂ interval hl hu
end SphericalLogEnergy.Sector

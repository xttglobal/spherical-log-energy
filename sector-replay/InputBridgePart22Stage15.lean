/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InputBridgePart22Stage14
noncomputable section
namespace SphericalLogEnergy.Sector
open Smale7 Smale7.C07
set_option maxHeartbeats 2500000
set_option maxRecDepth 32768
theorem part22_layout :
    inputPart22 = Array.ofFn (fun i : Fin 100 => inputBox (2200+i.val)) := by
  have hs : inputPart22.size = 100 := rfl
  apply Array.ext (hs.trans (by simp))
  intro k hk _
  rw [Array.getElem_ofFn]
  have hkc := hs ▸ hk
  rw [← getElem!_pos inputPart22 k hk,rawPart22 ⟨k,hkc⟩]
  obtain ⟨hl,hu⟩ := of_decide_eq_true (matchesAll22 k hkc)
  exact congrArg₂ interval hl hu
end SphericalLogEnergy.Sector

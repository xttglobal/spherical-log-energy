/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InputBridgePart25Stage6
noncomputable section
namespace SphericalLogEnergy.Sector
open Smale7 Smale7.C07
set_option maxHeartbeats 2500000
set_option maxRecDepth 32768
theorem part25_layout :
    inputPart25 = Array.ofFn (fun i : Fin 38 => inputBox (2500+i.val)) := by
  have hs : inputPart25.size = 38 := rfl
  apply Array.ext (hs.trans (by simp))
  intro k hk _
  rw [Array.getElem_ofFn]
  have hkc := hs ▸ hk
  rw [← getElem!_pos inputPart25 k hk,rawPart25 ⟨k,hkc⟩]
  obtain ⟨hl,hu⟩ := of_decide_eq_true (matchesAll25 k hkc)
  exact congrArg₂ interval hl hu
end SphericalLogEnergy.Sector

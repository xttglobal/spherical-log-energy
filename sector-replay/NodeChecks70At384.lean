/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots70
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection70valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (453+t.val) = true := by decide +kernel
theorem projection70valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (469+t.val) = true := by decide +kernel
theorem projection70valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (485+t.val) = true := by decide +kernel
theorem projection70valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (501+t.val) = true := by decide +kernel
theorem projection70valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (517+t.val) = true := by decide +kernel
theorem projection70valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (533+t.val) = true := by decide +kernel
theorem projection70valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (549+t.val) = true := by decide +kernel
theorem projection70valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (565+t.val) = true := by decide +kernel
end Smale7.C07

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots65
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection65valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (453+t.val) = true := by decide +kernel
theorem projection65valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (469+t.val) = true := by decide +kernel
theorem projection65valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (485+t.val) = true := by decide +kernel
theorem projection65valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (501+t.val) = true := by decide +kernel
theorem projection65valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (517+t.val) = true := by decide +kernel
theorem projection65valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (533+t.val) = true := by decide +kernel
theorem projection65valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (549+t.val) = true := by decide +kernel
theorem projection65valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (565+t.val) = true := by decide +kernel
end Smale7.C07

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots8
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection8valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (453+t.val) = true := by decide +kernel
theorem projection8valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (469+t.val) = true := by decide +kernel
theorem projection8valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (485+t.val) = true := by decide +kernel
theorem projection8valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (501+t.val) = true := by decide +kernel
theorem projection8valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (517+t.val) = true := by decide +kernel
theorem projection8valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (533+t.val) = true := by decide +kernel
theorem projection8valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (549+t.val) = true := by decide +kernel
theorem projection8valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (565+t.val) = true := by decide +kernel
end Smale7.C07

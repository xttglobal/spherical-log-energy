/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots8
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection8valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (709+t.val) = true := by decide +kernel
theorem projection8valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (725+t.val) = true := by decide +kernel
theorem projection8valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (741+t.val) = true := by decide +kernel
theorem projection8valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (757+t.val) = true := by decide +kernel
theorem projection8valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (773+t.val) = true := by decide +kernel
theorem projection8valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (789+t.val) = true := by decide +kernel
theorem projection8valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (805+t.val) = true := by decide +kernel
theorem projection8valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (821+t.val) = true := by decide +kernel
end Smale7.C07

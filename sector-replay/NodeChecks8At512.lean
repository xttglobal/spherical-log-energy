/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots8
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection8valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (581+t.val) = true := by decide +kernel
theorem projection8valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (597+t.val) = true := by decide +kernel
theorem projection8valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (613+t.val) = true := by decide +kernel
theorem projection8valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (629+t.val) = true := by decide +kernel
theorem projection8valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (645+t.val) = true := by decide +kernel
theorem projection8valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (661+t.val) = true := by decide +kernel
theorem projection8valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (677+t.val) = true := by decide +kernel
theorem projection8valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (693+t.val) = true := by decide +kernel
end Smale7.C07

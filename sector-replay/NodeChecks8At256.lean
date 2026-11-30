/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots8
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection8valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (325+t.val) = true := by decide +kernel
theorem projection8valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (341+t.val) = true := by decide +kernel
theorem projection8valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (357+t.val) = true := by decide +kernel
theorem projection8valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (373+t.val) = true := by decide +kernel
theorem projection8valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (389+t.val) = true := by decide +kernel
theorem projection8valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (405+t.val) = true := by decide +kernel
theorem projection8valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (421+t.val) = true := by decide +kernel
theorem projection8valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (437+t.val) = true := by decide +kernel
end Smale7.C07

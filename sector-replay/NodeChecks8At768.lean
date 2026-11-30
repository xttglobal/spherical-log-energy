/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots8
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection8valid768 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (837+t.val) = true := by decide +kernel
theorem projection8valid784 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (853+t.val) = true := by decide +kernel
theorem projection8valid800 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (869+t.val) = true := by decide +kernel
theorem projection8valid816 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (885+t.val) = true := by decide +kernel
theorem projection8valid832 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (901+t.val) = true := by decide +kernel
theorem projection8valid848 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (917+t.val) = true := by decide +kernel
theorem projection8valid864 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (933+t.val) = true := by decide +kernel
theorem projection8valid880 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (949+t.val) = true := by decide +kernel
end Smale7.C07

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots8
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection8valid896 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (965+t.val) = true := by decide +kernel
theorem projection8valid912 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (981+t.val) = true := by decide +kernel
theorem projection8valid928 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (997+t.val) = true := by decide +kernel
theorem projection8valid944 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (1013+t.val) = true := by decide +kernel
theorem projection8valid960 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (1029+t.val) = true := by decide +kernel
theorem projection8valid976 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (1045+t.val) = true := by decide +kernel
theorem projection8valid992 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (1061+t.val) = true := by decide +kernel
theorem projection8valid1008 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (1077+t.val) = true := by decide +kernel
end Smale7.C07

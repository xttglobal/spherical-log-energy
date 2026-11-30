/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots8
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection8valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (69+t.val) = true := by decide +kernel
theorem projection8valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (85+t.val) = true := by decide +kernel
theorem projection8valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (101+t.val) = true := by decide +kernel
theorem projection8valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (117+t.val) = true := by decide +kernel
theorem projection8valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (133+t.val) = true := by decide +kernel
theorem projection8valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (149+t.val) = true := by decide +kernel
theorem projection8valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (165+t.val) = true := by decide +kernel
theorem projection8valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap8 (181+t.val) = true := by decide +kernel
end Smale7.C07

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots65
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection65valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (69+t.val) = true := by decide +kernel
theorem projection65valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (85+t.val) = true := by decide +kernel
theorem projection65valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (101+t.val) = true := by decide +kernel
theorem projection65valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (117+t.val) = true := by decide +kernel
theorem projection65valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (133+t.val) = true := by decide +kernel
theorem projection65valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (149+t.val) = true := by decide +kernel
theorem projection65valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (165+t.val) = true := by decide +kernel
theorem projection65valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (181+t.val) = true := by decide +kernel
end Smale7.C07

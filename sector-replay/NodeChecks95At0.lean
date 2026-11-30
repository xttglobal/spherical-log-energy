/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots95
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection95valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (69+t.val) = true := by decide +kernel
theorem projection95valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (85+t.val) = true := by decide +kernel
theorem projection95valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (101+t.val) = true := by decide +kernel
theorem projection95valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (117+t.val) = true := by decide +kernel
theorem projection95valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (133+t.val) = true := by decide +kernel
theorem projection95valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (149+t.val) = true := by decide +kernel
theorem projection95valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (165+t.val) = true := by decide +kernel
theorem projection95valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (181+t.val) = true := by decide +kernel
end Smale7.C07

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots81
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection81valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap81 (69+t.val) = true := by decide +kernel
theorem projection81valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap81 (85+t.val) = true := by decide +kernel
theorem projection81valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap81 (101+t.val) = true := by decide +kernel
theorem projection81valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap81 (117+t.val) = true := by decide +kernel
theorem projection81valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap81 (133+t.val) = true := by decide +kernel
theorem projection81valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap81 (149+t.val) = true := by decide +kernel
theorem projection81valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap81 (165+t.val) = true := by decide +kernel
theorem projection81valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap81 (181+t.val) = true := by decide +kernel
end Smale7.C07

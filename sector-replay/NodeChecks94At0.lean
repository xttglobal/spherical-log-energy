/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots94
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection94valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (69+t.val) = true := by decide +kernel
theorem projection94valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (85+t.val) = true := by decide +kernel
theorem projection94valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (101+t.val) = true := by decide +kernel
theorem projection94valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (117+t.val) = true := by decide +kernel
theorem projection94valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (133+t.val) = true := by decide +kernel
theorem projection94valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (149+t.val) = true := by decide +kernel
theorem projection94valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (165+t.val) = true := by decide +kernel
theorem projection94valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (181+t.val) = true := by decide +kernel
end Smale7.C07

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots0
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection0valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap0 (69+t.val) = true := by decide +kernel
theorem projection0valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap0 (85+t.val) = true := by decide +kernel
theorem projection0valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap0 (101+t.val) = true := by decide +kernel
theorem projection0valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap0 (117+t.val) = true := by decide +kernel
theorem projection0valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap0 (133+t.val) = true := by decide +kernel
theorem projection0valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap0 (149+t.val) = true := by decide +kernel
theorem projection0valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap0 (165+t.val) = true := by decide +kernel
theorem projection0valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap0 (181+t.val) = true := by decide +kernel
end Smale7.C07

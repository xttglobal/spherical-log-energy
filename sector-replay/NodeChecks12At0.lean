/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots12
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection12valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (69+t.val) = true := by decide +kernel
theorem projection12valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (85+t.val) = true := by decide +kernel
theorem projection12valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (101+t.val) = true := by decide +kernel
theorem projection12valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (117+t.val) = true := by decide +kernel
theorem projection12valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (133+t.val) = true := by decide +kernel
theorem projection12valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (149+t.val) = true := by decide +kernel
theorem projection12valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (165+t.val) = true := by decide +kernel
theorem projection12valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (181+t.val) = true := by decide +kernel
end Smale7.C07

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots12
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection12valid896 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (965+t.val) = true := by decide +kernel
theorem projection12valid912 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (981+t.val) = true := by decide +kernel
theorem projection12valid928 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (997+t.val) = true := by decide +kernel
theorem projection12valid944 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (1013+t.val) = true := by decide +kernel
theorem projection12valid960 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (1029+t.val) = true := by decide +kernel
theorem projection12valid976 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (1045+t.val) = true := by decide +kernel
theorem projection12valid992 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (1061+t.val) = true := by decide +kernel
theorem projection12valid1008 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (1077+t.val) = true := by decide +kernel
end Smale7.C07

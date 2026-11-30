/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots64
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection64valid896 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (965+t.val) = true := by decide +kernel
theorem projection64valid912 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (981+t.val) = true := by decide +kernel
theorem projection64valid928 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (997+t.val) = true := by decide +kernel
theorem projection64valid944 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (1013+t.val) = true := by decide +kernel
theorem projection64valid960 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (1029+t.val) = true := by decide +kernel
theorem projection64valid976 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (1045+t.val) = true := by decide +kernel
theorem projection64valid992 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (1061+t.val) = true := by decide +kernel
theorem projection64valid1008 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (1077+t.val) = true := by decide +kernel
end Smale7.C07

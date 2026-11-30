/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots68
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection68valid896 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (965+t.val) = true := by decide +kernel
theorem projection68valid912 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (981+t.val) = true := by decide +kernel
theorem projection68valid928 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (997+t.val) = true := by decide +kernel
theorem projection68valid944 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (1013+t.val) = true := by decide +kernel
theorem projection68valid960 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (1029+t.val) = true := by decide +kernel
theorem projection68valid976 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (1045+t.val) = true := by decide +kernel
theorem projection68valid992 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (1061+t.val) = true := by decide +kernel
theorem projection68valid1008 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (1077+t.val) = true := by decide +kernel
end Smale7.C07

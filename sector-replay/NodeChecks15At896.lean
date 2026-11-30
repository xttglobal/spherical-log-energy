/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots15
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection15valid896 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (965+t.val) = true := by decide +kernel
theorem projection15valid912 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (981+t.val) = true := by decide +kernel
theorem projection15valid928 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (997+t.val) = true := by decide +kernel
theorem projection15valid944 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (1013+t.val) = true := by decide +kernel
theorem projection15valid960 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (1029+t.val) = true := by decide +kernel
theorem projection15valid976 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (1045+t.val) = true := by decide +kernel
theorem projection15valid992 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (1061+t.val) = true := by decide +kernel
theorem projection15valid1008 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (1077+t.val) = true := by decide +kernel
end Smale7.C07

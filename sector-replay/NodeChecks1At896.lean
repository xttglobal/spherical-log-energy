/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots1
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection1valid896 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (965+t.val) = true := by decide +kernel
theorem projection1valid912 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (981+t.val) = true := by decide +kernel
theorem projection1valid928 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (997+t.val) = true := by decide +kernel
theorem projection1valid944 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (1013+t.val) = true := by decide +kernel
theorem projection1valid960 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (1029+t.val) = true := by decide +kernel
theorem projection1valid976 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (1045+t.val) = true := by decide +kernel
theorem projection1valid992 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (1061+t.val) = true := by decide +kernel
theorem projection1valid1008 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (1077+t.val) = true := by decide +kernel
end Smale7.C07

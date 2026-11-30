/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots42
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection42valid896 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (965+t.val) = true := by decide +kernel
theorem projection42valid912 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (981+t.val) = true := by decide +kernel
theorem projection42valid928 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (997+t.val) = true := by decide +kernel
theorem projection42valid944 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (1013+t.val) = true := by decide +kernel
theorem projection42valid960 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (1029+t.val) = true := by decide +kernel
theorem projection42valid976 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (1045+t.val) = true := by decide +kernel
theorem projection42valid992 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (1061+t.val) = true := by decide +kernel
theorem projection42valid1008 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (1077+t.val) = true := by decide +kernel
end Smale7.C07

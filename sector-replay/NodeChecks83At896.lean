/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots83
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection83valid896 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (965+t.val) = true := by decide +kernel
theorem projection83valid912 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (981+t.val) = true := by decide +kernel
theorem projection83valid928 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (997+t.val) = true := by decide +kernel
theorem projection83valid944 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (1013+t.val) = true := by decide +kernel
theorem projection83valid960 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (1029+t.val) = true := by decide +kernel
theorem projection83valid976 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (1045+t.val) = true := by decide +kernel
theorem projection83valid992 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (1061+t.val) = true := by decide +kernel
theorem projection83valid1008 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (1077+t.val) = true := by decide +kernel
end Smale7.C07

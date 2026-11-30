/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots84
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection84valid896 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (965+t.val) = true := by decide +kernel
theorem projection84valid912 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (981+t.val) = true := by decide +kernel
theorem projection84valid928 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (997+t.val) = true := by decide +kernel
theorem projection84valid944 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (1013+t.val) = true := by decide +kernel
theorem projection84valid960 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (1029+t.val) = true := by decide +kernel
theorem projection84valid976 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (1045+t.val) = true := by decide +kernel
theorem projection84valid992 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (1061+t.val) = true := by decide +kernel
theorem projection84valid1008 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (1077+t.val) = true := by decide +kernel
end Smale7.C07

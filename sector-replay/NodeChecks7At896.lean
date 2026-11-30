/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots7
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection7valid896 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (965+t.val) = true := by decide +kernel
theorem projection7valid912 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (981+t.val) = true := by decide +kernel
theorem projection7valid928 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (997+t.val) = true := by decide +kernel
theorem projection7valid944 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (1013+t.val) = true := by decide +kernel
theorem projection7valid960 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (1029+t.val) = true := by decide +kernel
theorem projection7valid976 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (1045+t.val) = true := by decide +kernel
theorem projection7valid992 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (1061+t.val) = true := by decide +kernel
theorem projection7valid1008 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (1077+t.val) = true := by decide +kernel
end Smale7.C07

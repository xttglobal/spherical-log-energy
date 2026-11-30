/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots61
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection61valid896 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (965+t.val) = true := by decide +kernel
theorem projection61valid912 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (981+t.val) = true := by decide +kernel
theorem projection61valid928 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (997+t.val) = true := by decide +kernel
theorem projection61valid944 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (1013+t.val) = true := by decide +kernel
theorem projection61valid960 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (1029+t.val) = true := by decide +kernel
theorem projection61valid976 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (1045+t.val) = true := by decide +kernel
theorem projection61valid992 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (1061+t.val) = true := by decide +kernel
theorem projection61valid1008 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (1077+t.val) = true := by decide +kernel
end Smale7.C07

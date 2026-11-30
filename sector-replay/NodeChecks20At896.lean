/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots20
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection20valid896 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap20 (965+t.val) = true := by decide +kernel
theorem projection20valid912 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap20 (981+t.val) = true := by decide +kernel
theorem projection20valid928 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap20 (997+t.val) = true := by decide +kernel
theorem projection20valid944 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap20 (1013+t.val) = true := by decide +kernel
theorem projection20valid960 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap20 (1029+t.val) = true := by decide +kernel
theorem projection20valid976 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap20 (1045+t.val) = true := by decide +kernel
theorem projection20valid992 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap20 (1061+t.val) = true := by decide +kernel
theorem projection20valid1008 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap20 (1077+t.val) = true := by decide +kernel
end Smale7.C07

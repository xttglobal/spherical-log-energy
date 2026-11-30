/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots48
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection48valid896 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (965+t.val) = true := by decide +kernel
theorem projection48valid912 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (981+t.val) = true := by decide +kernel
theorem projection48valid928 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (997+t.val) = true := by decide +kernel
theorem projection48valid944 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (1013+t.val) = true := by decide +kernel
theorem projection48valid960 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (1029+t.val) = true := by decide +kernel
theorem projection48valid976 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (1045+t.val) = true := by decide +kernel
theorem projection48valid992 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (1061+t.val) = true := by decide +kernel
theorem projection48valid1008 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (1077+t.val) = true := by decide +kernel
end Smale7.C07

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots3
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection3valid896 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (965+t.val) = true := by decide +kernel
theorem projection3valid912 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (981+t.val) = true := by decide +kernel
theorem projection3valid928 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (997+t.val) = true := by decide +kernel
theorem projection3valid944 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (1013+t.val) = true := by decide +kernel
theorem projection3valid960 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (1029+t.val) = true := by decide +kernel
theorem projection3valid976 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (1045+t.val) = true := by decide +kernel
theorem projection3valid992 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (1061+t.val) = true := by decide +kernel
theorem projection3valid1008 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (1077+t.val) = true := by decide +kernel
end Smale7.C07

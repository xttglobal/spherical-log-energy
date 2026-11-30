/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots2
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection2valid896 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (965+t.val) = true := by decide +kernel
theorem projection2valid912 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (981+t.val) = true := by decide +kernel
theorem projection2valid928 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (997+t.val) = true := by decide +kernel
theorem projection2valid944 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (1013+t.val) = true := by decide +kernel
theorem projection2valid960 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (1029+t.val) = true := by decide +kernel
theorem projection2valid976 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (1045+t.val) = true := by decide +kernel
theorem projection2valid992 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (1061+t.val) = true := by decide +kernel
theorem projection2valid1008 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (1077+t.val) = true := by decide +kernel
end Smale7.C07

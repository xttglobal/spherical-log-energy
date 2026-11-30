/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots70
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection70valid896 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (965+t.val) = true := by decide +kernel
theorem projection70valid912 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (981+t.val) = true := by decide +kernel
theorem projection70valid928 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (997+t.val) = true := by decide +kernel
theorem projection70valid944 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (1013+t.val) = true := by decide +kernel
theorem projection70valid960 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (1029+t.val) = true := by decide +kernel
theorem projection70valid976 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (1045+t.val) = true := by decide +kernel
theorem projection70valid992 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (1061+t.val) = true := by decide +kernel
theorem projection70valid1008 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (1077+t.val) = true := by decide +kernel
end Smale7.C07

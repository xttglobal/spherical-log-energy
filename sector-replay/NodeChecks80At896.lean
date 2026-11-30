/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots80
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection80valid896 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (965+t.val) = true := by decide +kernel
theorem projection80valid912 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (981+t.val) = true := by decide +kernel
theorem projection80valid928 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (997+t.val) = true := by decide +kernel
theorem projection80valid944 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (1013+t.val) = true := by decide +kernel
theorem projection80valid960 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (1029+t.val) = true := by decide +kernel
theorem projection80valid976 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (1045+t.val) = true := by decide +kernel
theorem projection80valid992 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (1061+t.val) = true := by decide +kernel
theorem projection80valid1008 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (1077+t.val) = true := by decide +kernel
end Smale7.C07

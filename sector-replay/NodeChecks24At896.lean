/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots24
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection24valid896 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (965+t.val) = true := by decide +kernel
theorem projection24valid912 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (981+t.val) = true := by decide +kernel
theorem projection24valid928 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (997+t.val) = true := by decide +kernel
theorem projection24valid944 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (1013+t.val) = true := by decide +kernel
theorem projection24valid960 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (1029+t.val) = true := by decide +kernel
theorem projection24valid976 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (1045+t.val) = true := by decide +kernel
theorem projection24valid992 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (1061+t.val) = true := by decide +kernel
theorem projection24valid1008 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (1077+t.val) = true := by decide +kernel
end Smale7.C07

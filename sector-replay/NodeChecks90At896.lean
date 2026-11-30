/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots90
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection90valid896 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (965+t.val) = true := by decide +kernel
theorem projection90valid912 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (981+t.val) = true := by decide +kernel
theorem projection90valid928 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (997+t.val) = true := by decide +kernel
theorem projection90valid944 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (1013+t.val) = true := by decide +kernel
theorem projection90valid960 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (1029+t.val) = true := by decide +kernel
theorem projection90valid976 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (1045+t.val) = true := by decide +kernel
theorem projection90valid992 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (1061+t.val) = true := by decide +kernel
theorem projection90valid1008 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (1077+t.val) = true := by decide +kernel
end Smale7.C07

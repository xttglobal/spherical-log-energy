/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots9
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection9valid896 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (965+t.val) = true := by decide +kernel
theorem projection9valid912 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (981+t.val) = true := by decide +kernel
theorem projection9valid928 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (997+t.val) = true := by decide +kernel
theorem projection9valid944 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (1013+t.val) = true := by decide +kernel
theorem projection9valid960 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (1029+t.val) = true := by decide +kernel
theorem projection9valid976 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (1045+t.val) = true := by decide +kernel
theorem projection9valid992 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (1061+t.val) = true := by decide +kernel
theorem projection9valid1008 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (1077+t.val) = true := by decide +kernel
end Smale7.C07

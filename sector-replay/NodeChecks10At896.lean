/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots10
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection10valid896 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (965+t.val) = true := by decide +kernel
theorem projection10valid912 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (981+t.val) = true := by decide +kernel
theorem projection10valid928 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (997+t.val) = true := by decide +kernel
theorem projection10valid944 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (1013+t.val) = true := by decide +kernel
theorem projection10valid960 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (1029+t.val) = true := by decide +kernel
theorem projection10valid976 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (1045+t.val) = true := by decide +kernel
theorem projection10valid992 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (1061+t.val) = true := by decide +kernel
theorem projection10valid1008 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (1077+t.val) = true := by decide +kernel
end Smale7.C07

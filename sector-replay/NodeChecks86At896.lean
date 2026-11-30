/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots86
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection86valid896 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (965+t.val) = true := by decide +kernel
theorem projection86valid912 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (981+t.val) = true := by decide +kernel
theorem projection86valid928 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (997+t.val) = true := by decide +kernel
theorem projection86valid944 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (1013+t.val) = true := by decide +kernel
theorem projection86valid960 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (1029+t.val) = true := by decide +kernel
theorem projection86valid976 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (1045+t.val) = true := by decide +kernel
theorem projection86valid992 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (1061+t.val) = true := by decide +kernel
theorem projection86valid1008 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (1077+t.val) = true := by decide +kernel
end Smale7.C07

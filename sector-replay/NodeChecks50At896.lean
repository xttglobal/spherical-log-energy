/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots50
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection50valid896 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (965+t.val) = true := by decide +kernel
theorem projection50valid912 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (981+t.val) = true := by decide +kernel
theorem projection50valid928 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (997+t.val) = true := by decide +kernel
theorem projection50valid944 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (1013+t.val) = true := by decide +kernel
theorem projection50valid960 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (1029+t.val) = true := by decide +kernel
theorem projection50valid976 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (1045+t.val) = true := by decide +kernel
theorem projection50valid992 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (1061+t.val) = true := by decide +kernel
theorem projection50valid1008 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (1077+t.val) = true := by decide +kernel
end Smale7.C07

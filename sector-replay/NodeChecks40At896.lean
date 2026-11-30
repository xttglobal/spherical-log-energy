/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots40
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection40valid896 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (965+t.val) = true := by decide +kernel
theorem projection40valid912 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (981+t.val) = true := by decide +kernel
theorem projection40valid928 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (997+t.val) = true := by decide +kernel
theorem projection40valid944 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (1013+t.val) = true := by decide +kernel
theorem projection40valid960 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (1029+t.val) = true := by decide +kernel
theorem projection40valid976 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (1045+t.val) = true := by decide +kernel
theorem projection40valid992 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (1061+t.val) = true := by decide +kernel
theorem projection40valid1008 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (1077+t.val) = true := by decide +kernel
end Smale7.C07

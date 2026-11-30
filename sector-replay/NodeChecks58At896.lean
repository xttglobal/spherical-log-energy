/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots58
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection58valid896 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap58 (965+t.val) = true := by decide +kernel
theorem projection58valid912 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap58 (981+t.val) = true := by decide +kernel
theorem projection58valid928 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap58 (997+t.val) = true := by decide +kernel
theorem projection58valid944 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap58 (1013+t.val) = true := by decide +kernel
theorem projection58valid960 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap58 (1029+t.val) = true := by decide +kernel
theorem projection58valid976 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap58 (1045+t.val) = true := by decide +kernel
theorem projection58valid992 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap58 (1061+t.val) = true := by decide +kernel
theorem projection58valid1008 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap58 (1077+t.val) = true := by decide +kernel
end Smale7.C07

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots93
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection93valid896 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (965+t.val) = true := by decide +kernel
theorem projection93valid912 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (981+t.val) = true := by decide +kernel
theorem projection93valid928 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (997+t.val) = true := by decide +kernel
theorem projection93valid944 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (1013+t.val) = true := by decide +kernel
theorem projection93valid960 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (1029+t.val) = true := by decide +kernel
theorem projection93valid976 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (1045+t.val) = true := by decide +kernel
theorem projection93valid992 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (1061+t.val) = true := by decide +kernel
theorem projection93valid1008 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (1077+t.val) = true := by decide +kernel
end Smale7.C07

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots60
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection60valid896 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (965+t.val) = true := by decide +kernel
theorem projection60valid912 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (981+t.val) = true := by decide +kernel
theorem projection60valid928 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (997+t.val) = true := by decide +kernel
theorem projection60valid944 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (1013+t.val) = true := by decide +kernel
theorem projection60valid960 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (1029+t.val) = true := by decide +kernel
theorem projection60valid976 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (1045+t.val) = true := by decide +kernel
theorem projection60valid992 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (1061+t.val) = true := by decide +kernel
theorem projection60valid1008 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (1077+t.val) = true := by decide +kernel
end Smale7.C07

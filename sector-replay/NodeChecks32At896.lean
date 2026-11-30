/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots32
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection32valid896 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (965+t.val) = true := by decide +kernel
theorem projection32valid912 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (981+t.val) = true := by decide +kernel
theorem projection32valid928 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (997+t.val) = true := by decide +kernel
theorem projection32valid944 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (1013+t.val) = true := by decide +kernel
theorem projection32valid960 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (1029+t.val) = true := by decide +kernel
theorem projection32valid976 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (1045+t.val) = true := by decide +kernel
theorem projection32valid992 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (1061+t.val) = true := by decide +kernel
theorem projection32valid1008 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (1077+t.val) = true := by decide +kernel
end Smale7.C07

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots72
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection72valid896 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (965+t.val) = true := by decide +kernel
theorem projection72valid912 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (981+t.val) = true := by decide +kernel
theorem projection72valid928 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (997+t.val) = true := by decide +kernel
theorem projection72valid944 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (1013+t.val) = true := by decide +kernel
theorem projection72valid960 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (1029+t.val) = true := by decide +kernel
theorem projection72valid976 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (1045+t.val) = true := by decide +kernel
theorem projection72valid992 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (1061+t.val) = true := by decide +kernel
theorem projection72valid1008 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (1077+t.val) = true := by decide +kernel
end Smale7.C07

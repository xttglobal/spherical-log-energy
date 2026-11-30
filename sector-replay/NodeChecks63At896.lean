/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots63
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection63valid896 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (965+t.val) = true := by decide +kernel
theorem projection63valid912 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (981+t.val) = true := by decide +kernel
theorem projection63valid928 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (997+t.val) = true := by decide +kernel
theorem projection63valid944 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (1013+t.val) = true := by decide +kernel
theorem projection63valid960 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (1029+t.val) = true := by decide +kernel
theorem projection63valid976 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (1045+t.val) = true := by decide +kernel
theorem projection63valid992 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (1061+t.val) = true := by decide +kernel
theorem projection63valid1008 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (1077+t.val) = true := by decide +kernel
end Smale7.C07

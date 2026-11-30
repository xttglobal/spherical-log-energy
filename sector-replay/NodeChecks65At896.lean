/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots65
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection65valid896 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (965+t.val) = true := by decide +kernel
theorem projection65valid912 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (981+t.val) = true := by decide +kernel
theorem projection65valid928 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (997+t.val) = true := by decide +kernel
theorem projection65valid944 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (1013+t.val) = true := by decide +kernel
theorem projection65valid960 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (1029+t.val) = true := by decide +kernel
theorem projection65valid976 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (1045+t.val) = true := by decide +kernel
theorem projection65valid992 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (1061+t.val) = true := by decide +kernel
theorem projection65valid1008 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (1077+t.val) = true := by decide +kernel
end Smale7.C07

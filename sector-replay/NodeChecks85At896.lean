/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots85
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection85valid896 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (965+t.val) = true := by decide +kernel
theorem projection85valid912 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (981+t.val) = true := by decide +kernel
theorem projection85valid928 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (997+t.val) = true := by decide +kernel
theorem projection85valid944 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (1013+t.val) = true := by decide +kernel
theorem projection85valid960 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (1029+t.val) = true := by decide +kernel
theorem projection85valid976 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (1045+t.val) = true := by decide +kernel
theorem projection85valid992 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (1061+t.val) = true := by decide +kernel
theorem projection85valid1008 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (1077+t.val) = true := by decide +kernel
end Smale7.C07

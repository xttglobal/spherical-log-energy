/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots30
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection30valid896 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (965+t.val) = true := by decide +kernel
theorem projection30valid912 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (981+t.val) = true := by decide +kernel
theorem projection30valid928 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (997+t.val) = true := by decide +kernel
theorem projection30valid944 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (1013+t.val) = true := by decide +kernel
theorem projection30valid960 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (1029+t.val) = true := by decide +kernel
theorem projection30valid976 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (1045+t.val) = true := by decide +kernel
theorem projection30valid992 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (1061+t.val) = true := by decide +kernel
theorem projection30valid1008 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (1077+t.val) = true := by decide +kernel
end Smale7.C07

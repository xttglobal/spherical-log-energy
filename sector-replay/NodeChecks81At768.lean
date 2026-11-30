/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots81
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection81valid768 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap81 (837+t.val) = true := by decide +kernel
theorem projection81valid784 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap81 (853+t.val) = true := by decide +kernel
theorem projection81valid800 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap81 (869+t.val) = true := by decide +kernel
theorem projection81valid816 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap81 (885+t.val) = true := by decide +kernel
theorem projection81valid832 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap81 (901+t.val) = true := by decide +kernel
theorem projection81valid848 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap81 (917+t.val) = true := by decide +kernel
theorem projection81valid864 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap81 (933+t.val) = true := by decide +kernel
theorem projection81valid880 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap81 (949+t.val) = true := by decide +kernel
end Smale7.C07

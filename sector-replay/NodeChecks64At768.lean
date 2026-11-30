/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots64
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection64valid768 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (837+t.val) = true := by decide +kernel
theorem projection64valid784 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (853+t.val) = true := by decide +kernel
theorem projection64valid800 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (869+t.val) = true := by decide +kernel
theorem projection64valid816 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (885+t.val) = true := by decide +kernel
theorem projection64valid832 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (901+t.val) = true := by decide +kernel
theorem projection64valid848 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (917+t.val) = true := by decide +kernel
theorem projection64valid864 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (933+t.val) = true := by decide +kernel
theorem projection64valid880 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (949+t.val) = true := by decide +kernel
end Smale7.C07

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots12
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection12valid768 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (837+t.val) = true := by decide +kernel
theorem projection12valid784 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (853+t.val) = true := by decide +kernel
theorem projection12valid800 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (869+t.val) = true := by decide +kernel
theorem projection12valid816 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (885+t.val) = true := by decide +kernel
theorem projection12valid832 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (901+t.val) = true := by decide +kernel
theorem projection12valid848 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (917+t.val) = true := by decide +kernel
theorem projection12valid864 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (933+t.val) = true := by decide +kernel
theorem projection12valid880 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (949+t.val) = true := by decide +kernel
end Smale7.C07

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots50
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection50valid768 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (837+t.val) = true := by decide +kernel
theorem projection50valid784 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (853+t.val) = true := by decide +kernel
theorem projection50valid800 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (869+t.val) = true := by decide +kernel
theorem projection50valid816 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (885+t.val) = true := by decide +kernel
theorem projection50valid832 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (901+t.val) = true := by decide +kernel
theorem projection50valid848 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (917+t.val) = true := by decide +kernel
theorem projection50valid864 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (933+t.val) = true := by decide +kernel
theorem projection50valid880 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (949+t.val) = true := by decide +kernel
end Smale7.C07

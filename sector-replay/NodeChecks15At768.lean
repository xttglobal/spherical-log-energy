/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots15
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection15valid768 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (837+t.val) = true := by decide +kernel
theorem projection15valid784 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (853+t.val) = true := by decide +kernel
theorem projection15valid800 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (869+t.val) = true := by decide +kernel
theorem projection15valid816 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (885+t.val) = true := by decide +kernel
theorem projection15valid832 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (901+t.val) = true := by decide +kernel
theorem projection15valid848 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (917+t.val) = true := by decide +kernel
theorem projection15valid864 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (933+t.val) = true := by decide +kernel
theorem projection15valid880 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (949+t.val) = true := by decide +kernel
end Smale7.C07

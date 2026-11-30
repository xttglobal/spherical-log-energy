/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots94
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection94valid768 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (837+t.val) = true := by decide +kernel
theorem projection94valid784 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (853+t.val) = true := by decide +kernel
theorem projection94valid800 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (869+t.val) = true := by decide +kernel
theorem projection94valid816 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (885+t.val) = true := by decide +kernel
theorem projection94valid832 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (901+t.val) = true := by decide +kernel
theorem projection94valid848 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (917+t.val) = true := by decide +kernel
theorem projection94valid864 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (933+t.val) = true := by decide +kernel
theorem projection94valid880 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (949+t.val) = true := by decide +kernel
end Smale7.C07

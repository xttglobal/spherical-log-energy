/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots1
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection1valid768 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (837+t.val) = true := by decide +kernel
theorem projection1valid784 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (853+t.val) = true := by decide +kernel
theorem projection1valid800 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (869+t.val) = true := by decide +kernel
theorem projection1valid816 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (885+t.val) = true := by decide +kernel
theorem projection1valid832 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (901+t.val) = true := by decide +kernel
theorem projection1valid848 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (917+t.val) = true := by decide +kernel
theorem projection1valid864 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (933+t.val) = true := by decide +kernel
theorem projection1valid880 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (949+t.val) = true := by decide +kernel
end Smale7.C07

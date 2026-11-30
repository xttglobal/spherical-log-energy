/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots83
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection83valid768 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (837+t.val) = true := by decide +kernel
theorem projection83valid784 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (853+t.val) = true := by decide +kernel
theorem projection83valid800 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (869+t.val) = true := by decide +kernel
theorem projection83valid816 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (885+t.val) = true := by decide +kernel
theorem projection83valid832 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (901+t.val) = true := by decide +kernel
theorem projection83valid848 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (917+t.val) = true := by decide +kernel
theorem projection83valid864 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (933+t.val) = true := by decide +kernel
theorem projection83valid880 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (949+t.val) = true := by decide +kernel
end Smale7.C07

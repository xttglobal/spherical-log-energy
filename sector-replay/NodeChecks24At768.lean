/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots24
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection24valid768 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (837+t.val) = true := by decide +kernel
theorem projection24valid784 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (853+t.val) = true := by decide +kernel
theorem projection24valid800 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (869+t.val) = true := by decide +kernel
theorem projection24valid816 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (885+t.val) = true := by decide +kernel
theorem projection24valid832 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (901+t.val) = true := by decide +kernel
theorem projection24valid848 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (917+t.val) = true := by decide +kernel
theorem projection24valid864 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (933+t.val) = true := by decide +kernel
theorem projection24valid880 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (949+t.val) = true := by decide +kernel
end Smale7.C07

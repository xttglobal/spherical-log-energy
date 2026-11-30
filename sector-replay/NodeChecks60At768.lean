/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots60
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection60valid768 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (837+t.val) = true := by decide +kernel
theorem projection60valid784 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (853+t.val) = true := by decide +kernel
theorem projection60valid800 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (869+t.val) = true := by decide +kernel
theorem projection60valid816 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (885+t.val) = true := by decide +kernel
theorem projection60valid832 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (901+t.val) = true := by decide +kernel
theorem projection60valid848 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (917+t.val) = true := by decide +kernel
theorem projection60valid864 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (933+t.val) = true := by decide +kernel
theorem projection60valid880 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (949+t.val) = true := by decide +kernel
end Smale7.C07

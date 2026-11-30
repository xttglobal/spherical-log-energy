/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots42
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection42valid768 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (837+t.val) = true := by decide +kernel
theorem projection42valid784 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (853+t.val) = true := by decide +kernel
theorem projection42valid800 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (869+t.val) = true := by decide +kernel
theorem projection42valid816 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (885+t.val) = true := by decide +kernel
theorem projection42valid832 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (901+t.val) = true := by decide +kernel
theorem projection42valid848 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (917+t.val) = true := by decide +kernel
theorem projection42valid864 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (933+t.val) = true := by decide +kernel
theorem projection42valid880 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (949+t.val) = true := by decide +kernel
end Smale7.C07

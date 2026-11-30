/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots21
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection21valid768 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap21 (837+t.val) = true := by decide +kernel
theorem projection21valid784 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap21 (853+t.val) = true := by decide +kernel
theorem projection21valid800 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap21 (869+t.val) = true := by decide +kernel
theorem projection21valid816 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap21 (885+t.val) = true := by decide +kernel
theorem projection21valid832 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap21 (901+t.val) = true := by decide +kernel
theorem projection21valid848 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap21 (917+t.val) = true := by decide +kernel
theorem projection21valid864 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap21 (933+t.val) = true := by decide +kernel
theorem projection21valid880 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap21 (949+t.val) = true := by decide +kernel
end Smale7.C07

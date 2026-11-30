/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots84
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection84valid768 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (837+t.val) = true := by decide +kernel
theorem projection84valid784 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (853+t.val) = true := by decide +kernel
theorem projection84valid800 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (869+t.val) = true := by decide +kernel
theorem projection84valid816 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (885+t.val) = true := by decide +kernel
theorem projection84valid832 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (901+t.val) = true := by decide +kernel
theorem projection84valid848 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (917+t.val) = true := by decide +kernel
theorem projection84valid864 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (933+t.val) = true := by decide +kernel
theorem projection84valid880 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (949+t.val) = true := by decide +kernel
end Smale7.C07

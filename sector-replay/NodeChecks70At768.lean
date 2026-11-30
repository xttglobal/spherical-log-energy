/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots70
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection70valid768 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (837+t.val) = true := by decide +kernel
theorem projection70valid784 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (853+t.val) = true := by decide +kernel
theorem projection70valid800 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (869+t.val) = true := by decide +kernel
theorem projection70valid816 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (885+t.val) = true := by decide +kernel
theorem projection70valid832 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (901+t.val) = true := by decide +kernel
theorem projection70valid848 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (917+t.val) = true := by decide +kernel
theorem projection70valid864 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (933+t.val) = true := by decide +kernel
theorem projection70valid880 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (949+t.val) = true := by decide +kernel
end Smale7.C07

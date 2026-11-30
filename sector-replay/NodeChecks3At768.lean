/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots3
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection3valid768 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (837+t.val) = true := by decide +kernel
theorem projection3valid784 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (853+t.val) = true := by decide +kernel
theorem projection3valid800 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (869+t.val) = true := by decide +kernel
theorem projection3valid816 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (885+t.val) = true := by decide +kernel
theorem projection3valid832 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (901+t.val) = true := by decide +kernel
theorem projection3valid848 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (917+t.val) = true := by decide +kernel
theorem projection3valid864 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (933+t.val) = true := by decide +kernel
theorem projection3valid880 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (949+t.val) = true := by decide +kernel
end Smale7.C07

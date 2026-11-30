/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots2
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection2valid768 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (837+t.val) = true := by decide +kernel
theorem projection2valid784 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (853+t.val) = true := by decide +kernel
theorem projection2valid800 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (869+t.val) = true := by decide +kernel
theorem projection2valid816 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (885+t.val) = true := by decide +kernel
theorem projection2valid832 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (901+t.val) = true := by decide +kernel
theorem projection2valid848 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (917+t.val) = true := by decide +kernel
theorem projection2valid864 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (933+t.val) = true := by decide +kernel
theorem projection2valid880 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (949+t.val) = true := by decide +kernel
end Smale7.C07

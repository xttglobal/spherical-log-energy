/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots11
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection11valid768 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (837+t.val) = true := by decide +kernel
theorem projection11valid784 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (853+t.val) = true := by decide +kernel
theorem projection11valid800 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (869+t.val) = true := by decide +kernel
theorem projection11valid816 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (885+t.val) = true := by decide +kernel
theorem projection11valid832 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (901+t.val) = true := by decide +kernel
theorem projection11valid848 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (917+t.val) = true := by decide +kernel
theorem projection11valid864 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (933+t.val) = true := by decide +kernel
theorem projection11valid880 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (949+t.val) = true := by decide +kernel
end Smale7.C07

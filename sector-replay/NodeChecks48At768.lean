/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots48
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection48valid768 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (837+t.val) = true := by decide +kernel
theorem projection48valid784 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (853+t.val) = true := by decide +kernel
theorem projection48valid800 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (869+t.val) = true := by decide +kernel
theorem projection48valid816 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (885+t.val) = true := by decide +kernel
theorem projection48valid832 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (901+t.val) = true := by decide +kernel
theorem projection48valid848 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (917+t.val) = true := by decide +kernel
theorem projection48valid864 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (933+t.val) = true := by decide +kernel
theorem projection48valid880 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (949+t.val) = true := by decide +kernel
end Smale7.C07

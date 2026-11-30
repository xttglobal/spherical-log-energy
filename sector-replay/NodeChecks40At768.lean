/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots40
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection40valid768 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (837+t.val) = true := by decide +kernel
theorem projection40valid784 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (853+t.val) = true := by decide +kernel
theorem projection40valid800 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (869+t.val) = true := by decide +kernel
theorem projection40valid816 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (885+t.val) = true := by decide +kernel
theorem projection40valid832 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (901+t.val) = true := by decide +kernel
theorem projection40valid848 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (917+t.val) = true := by decide +kernel
theorem projection40valid864 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (933+t.val) = true := by decide +kernel
theorem projection40valid880 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (949+t.val) = true := by decide +kernel
end Smale7.C07

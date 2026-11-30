/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots93
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection93valid768 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (837+t.val) = true := by decide +kernel
theorem projection93valid784 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (853+t.val) = true := by decide +kernel
theorem projection93valid800 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (869+t.val) = true := by decide +kernel
theorem projection93valid816 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (885+t.val) = true := by decide +kernel
theorem projection93valid832 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (901+t.val) = true := by decide +kernel
theorem projection93valid848 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (917+t.val) = true := by decide +kernel
theorem projection93valid864 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (933+t.val) = true := by decide +kernel
theorem projection93valid880 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (949+t.val) = true := by decide +kernel
end Smale7.C07

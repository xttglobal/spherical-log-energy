/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots80
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection80valid768 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (837+t.val) = true := by decide +kernel
theorem projection80valid784 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (853+t.val) = true := by decide +kernel
theorem projection80valid800 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (869+t.val) = true := by decide +kernel
theorem projection80valid816 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (885+t.val) = true := by decide +kernel
theorem projection80valid832 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (901+t.val) = true := by decide +kernel
theorem projection80valid848 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (917+t.val) = true := by decide +kernel
theorem projection80valid864 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (933+t.val) = true := by decide +kernel
theorem projection80valid880 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (949+t.val) = true := by decide +kernel
end Smale7.C07

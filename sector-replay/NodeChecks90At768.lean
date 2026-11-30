/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots90
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection90valid768 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (837+t.val) = true := by decide +kernel
theorem projection90valid784 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (853+t.val) = true := by decide +kernel
theorem projection90valid800 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (869+t.val) = true := by decide +kernel
theorem projection90valid816 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (885+t.val) = true := by decide +kernel
theorem projection90valid832 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (901+t.val) = true := by decide +kernel
theorem projection90valid848 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (917+t.val) = true := by decide +kernel
theorem projection90valid864 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (933+t.val) = true := by decide +kernel
theorem projection90valid880 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (949+t.val) = true := by decide +kernel
end Smale7.C07

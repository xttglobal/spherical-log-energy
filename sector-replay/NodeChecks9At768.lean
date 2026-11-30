/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots9
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection9valid768 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (837+t.val) = true := by decide +kernel
theorem projection9valid784 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (853+t.val) = true := by decide +kernel
theorem projection9valid800 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (869+t.val) = true := by decide +kernel
theorem projection9valid816 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (885+t.val) = true := by decide +kernel
theorem projection9valid832 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (901+t.val) = true := by decide +kernel
theorem projection9valid848 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (917+t.val) = true := by decide +kernel
theorem projection9valid864 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (933+t.val) = true := by decide +kernel
theorem projection9valid880 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (949+t.val) = true := by decide +kernel
end Smale7.C07

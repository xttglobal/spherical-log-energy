/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots16
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection16valid768 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (837+t.val) = true := by decide +kernel
theorem projection16valid784 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (853+t.val) = true := by decide +kernel
theorem projection16valid800 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (869+t.val) = true := by decide +kernel
theorem projection16valid816 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (885+t.val) = true := by decide +kernel
theorem projection16valid832 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (901+t.val) = true := by decide +kernel
theorem projection16valid848 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (917+t.val) = true := by decide +kernel
theorem projection16valid864 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (933+t.val) = true := by decide +kernel
theorem projection16valid880 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (949+t.val) = true := by decide +kernel
end Smale7.C07

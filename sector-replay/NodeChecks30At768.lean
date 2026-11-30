/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots30
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection30valid768 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (837+t.val) = true := by decide +kernel
theorem projection30valid784 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (853+t.val) = true := by decide +kernel
theorem projection30valid800 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (869+t.val) = true := by decide +kernel
theorem projection30valid816 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (885+t.val) = true := by decide +kernel
theorem projection30valid832 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (901+t.val) = true := by decide +kernel
theorem projection30valid848 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (917+t.val) = true := by decide +kernel
theorem projection30valid864 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (933+t.val) = true := by decide +kernel
theorem projection30valid880 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (949+t.val) = true := by decide +kernel
end Smale7.C07

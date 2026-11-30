/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots92
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection92valid768 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (837+t.val) = true := by decide +kernel
theorem projection92valid784 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (853+t.val) = true := by decide +kernel
theorem projection92valid800 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (869+t.val) = true := by decide +kernel
theorem projection92valid816 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (885+t.val) = true := by decide +kernel
theorem projection92valid832 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (901+t.val) = true := by decide +kernel
theorem projection92valid848 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (917+t.val) = true := by decide +kernel
theorem projection92valid864 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (933+t.val) = true := by decide +kernel
theorem projection92valid880 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (949+t.val) = true := by decide +kernel
end Smale7.C07

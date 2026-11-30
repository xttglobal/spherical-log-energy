/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots7
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection7valid768 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (837+t.val) = true := by decide +kernel
theorem projection7valid784 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (853+t.val) = true := by decide +kernel
theorem projection7valid800 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (869+t.val) = true := by decide +kernel
theorem projection7valid816 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (885+t.val) = true := by decide +kernel
theorem projection7valid832 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (901+t.val) = true := by decide +kernel
theorem projection7valid848 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (917+t.val) = true := by decide +kernel
theorem projection7valid864 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (933+t.val) = true := by decide +kernel
theorem projection7valid880 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (949+t.val) = true := by decide +kernel
end Smale7.C07

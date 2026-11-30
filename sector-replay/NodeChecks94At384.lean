/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots94
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection94valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (453+t.val) = true := by decide +kernel
theorem projection94valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (469+t.val) = true := by decide +kernel
theorem projection94valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (485+t.val) = true := by decide +kernel
theorem projection94valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (501+t.val) = true := by decide +kernel
theorem projection94valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (517+t.val) = true := by decide +kernel
theorem projection94valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (533+t.val) = true := by decide +kernel
theorem projection94valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (549+t.val) = true := by decide +kernel
theorem projection94valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (565+t.val) = true := by decide +kernel
end Smale7.C07

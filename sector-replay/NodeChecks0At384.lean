/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots0
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection0valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap0 (453+t.val) = true := by decide +kernel
theorem projection0valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap0 (469+t.val) = true := by decide +kernel
theorem projection0valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap0 (485+t.val) = true := by decide +kernel
theorem projection0valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap0 (501+t.val) = true := by decide +kernel
theorem projection0valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap0 (517+t.val) = true := by decide +kernel
theorem projection0valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap0 (533+t.val) = true := by decide +kernel
theorem projection0valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap0 (549+t.val) = true := by decide +kernel
theorem projection0valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap0 (565+t.val) = true := by decide +kernel
end Smale7.C07

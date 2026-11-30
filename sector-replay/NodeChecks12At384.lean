/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots12
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection12valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (453+t.val) = true := by decide +kernel
theorem projection12valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (469+t.val) = true := by decide +kernel
theorem projection12valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (485+t.val) = true := by decide +kernel
theorem projection12valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (501+t.val) = true := by decide +kernel
theorem projection12valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (517+t.val) = true := by decide +kernel
theorem projection12valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (533+t.val) = true := by decide +kernel
theorem projection12valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (549+t.val) = true := by decide +kernel
theorem projection12valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (565+t.val) = true := by decide +kernel
end Smale7.C07

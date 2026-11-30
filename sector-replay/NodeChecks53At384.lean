/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots53
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection53valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap53 (453+t.val) = true := by decide +kernel
theorem projection53valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap53 (469+t.val) = true := by decide +kernel
theorem projection53valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap53 (485+t.val) = true := by decide +kernel
theorem projection53valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap53 (501+t.val) = true := by decide +kernel
theorem projection53valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap53 (517+t.val) = true := by decide +kernel
theorem projection53valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap53 (533+t.val) = true := by decide +kernel
theorem projection53valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap53 (549+t.val) = true := by decide +kernel
theorem projection53valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap53 (565+t.val) = true := by decide +kernel
end Smale7.C07

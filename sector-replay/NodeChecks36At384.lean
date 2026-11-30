/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots36
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection36valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap36 (453+t.val) = true := by decide +kernel
theorem projection36valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap36 (469+t.val) = true := by decide +kernel
theorem projection36valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap36 (485+t.val) = true := by decide +kernel
theorem projection36valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap36 (501+t.val) = true := by decide +kernel
theorem projection36valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap36 (517+t.val) = true := by decide +kernel
theorem projection36valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap36 (533+t.val) = true := by decide +kernel
theorem projection36valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap36 (549+t.val) = true := by decide +kernel
theorem projection36valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap36 (565+t.val) = true := by decide +kernel
end Smale7.C07

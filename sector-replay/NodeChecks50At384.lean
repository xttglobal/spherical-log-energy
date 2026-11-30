/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots50
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection50valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (453+t.val) = true := by decide +kernel
theorem projection50valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (469+t.val) = true := by decide +kernel
theorem projection50valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (485+t.val) = true := by decide +kernel
theorem projection50valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (501+t.val) = true := by decide +kernel
theorem projection50valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (517+t.val) = true := by decide +kernel
theorem projection50valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (533+t.val) = true := by decide +kernel
theorem projection50valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (549+t.val) = true := by decide +kernel
theorem projection50valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (565+t.val) = true := by decide +kernel
end Smale7.C07

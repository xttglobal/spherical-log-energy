/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots15
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection15valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (453+t.val) = true := by decide +kernel
theorem projection15valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (469+t.val) = true := by decide +kernel
theorem projection15valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (485+t.val) = true := by decide +kernel
theorem projection15valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (501+t.val) = true := by decide +kernel
theorem projection15valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (517+t.val) = true := by decide +kernel
theorem projection15valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (533+t.val) = true := by decide +kernel
theorem projection15valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (549+t.val) = true := by decide +kernel
theorem projection15valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (565+t.val) = true := by decide +kernel
end Smale7.C07

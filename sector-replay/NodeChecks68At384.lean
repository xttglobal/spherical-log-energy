/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots68
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection68valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (453+t.val) = true := by decide +kernel
theorem projection68valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (469+t.val) = true := by decide +kernel
theorem projection68valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (485+t.val) = true := by decide +kernel
theorem projection68valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (501+t.val) = true := by decide +kernel
theorem projection68valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (517+t.val) = true := by decide +kernel
theorem projection68valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (533+t.val) = true := by decide +kernel
theorem projection68valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (549+t.val) = true := by decide +kernel
theorem projection68valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (565+t.val) = true := by decide +kernel
end Smale7.C07

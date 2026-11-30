/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots81
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection81valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap81 (453+t.val) = true := by decide +kernel
theorem projection81valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap81 (469+t.val) = true := by decide +kernel
theorem projection81valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap81 (485+t.val) = true := by decide +kernel
theorem projection81valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap81 (501+t.val) = true := by decide +kernel
theorem projection81valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap81 (517+t.val) = true := by decide +kernel
theorem projection81valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap81 (533+t.val) = true := by decide +kernel
theorem projection81valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap81 (549+t.val) = true := by decide +kernel
theorem projection81valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap81 (565+t.val) = true := by decide +kernel
end Smale7.C07

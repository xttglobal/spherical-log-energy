/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots95
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection95valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (453+t.val) = true := by decide +kernel
theorem projection95valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (469+t.val) = true := by decide +kernel
theorem projection95valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (485+t.val) = true := by decide +kernel
theorem projection95valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (501+t.val) = true := by decide +kernel
theorem projection95valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (517+t.val) = true := by decide +kernel
theorem projection95valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (533+t.val) = true := by decide +kernel
theorem projection95valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (549+t.val) = true := by decide +kernel
theorem projection95valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (565+t.val) = true := by decide +kernel
end Smale7.C07

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots38
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection38valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap38 (453+t.val) = true := by decide +kernel
theorem projection38valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap38 (469+t.val) = true := by decide +kernel
theorem projection38valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap38 (485+t.val) = true := by decide +kernel
theorem projection38valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap38 (501+t.val) = true := by decide +kernel
theorem projection38valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap38 (517+t.val) = true := by decide +kernel
theorem projection38valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap38 (533+t.val) = true := by decide +kernel
theorem projection38valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap38 (549+t.val) = true := by decide +kernel
theorem projection38valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap38 (565+t.val) = true := by decide +kernel
end Smale7.C07

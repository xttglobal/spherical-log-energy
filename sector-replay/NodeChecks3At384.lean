/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots3
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection3valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (453+t.val) = true := by decide +kernel
theorem projection3valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (469+t.val) = true := by decide +kernel
theorem projection3valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (485+t.val) = true := by decide +kernel
theorem projection3valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (501+t.val) = true := by decide +kernel
theorem projection3valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (517+t.val) = true := by decide +kernel
theorem projection3valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (533+t.val) = true := by decide +kernel
theorem projection3valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (549+t.val) = true := by decide +kernel
theorem projection3valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (565+t.val) = true := by decide +kernel
end Smale7.C07

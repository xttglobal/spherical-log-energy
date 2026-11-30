/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots43
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection43valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap43 (453+t.val) = true := by decide +kernel
theorem projection43valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap43 (469+t.val) = true := by decide +kernel
theorem projection43valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap43 (485+t.val) = true := by decide +kernel
theorem projection43valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap43 (501+t.val) = true := by decide +kernel
theorem projection43valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap43 (517+t.val) = true := by decide +kernel
theorem projection43valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap43 (533+t.val) = true := by decide +kernel
theorem projection43valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap43 (549+t.val) = true := by decide +kernel
theorem projection43valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap43 (565+t.val) = true := by decide +kernel
end Smale7.C07

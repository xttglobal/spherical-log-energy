/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots39
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection39valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap39 (453+t.val) = true := by decide +kernel
theorem projection39valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap39 (469+t.val) = true := by decide +kernel
theorem projection39valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap39 (485+t.val) = true := by decide +kernel
theorem projection39valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap39 (501+t.val) = true := by decide +kernel
theorem projection39valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap39 (517+t.val) = true := by decide +kernel
theorem projection39valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap39 (533+t.val) = true := by decide +kernel
theorem projection39valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap39 (549+t.val) = true := by decide +kernel
theorem projection39valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap39 (565+t.val) = true := by decide +kernel
end Smale7.C07

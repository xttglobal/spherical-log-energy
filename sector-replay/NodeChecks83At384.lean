/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots83
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection83valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (453+t.val) = true := by decide +kernel
theorem projection83valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (469+t.val) = true := by decide +kernel
theorem projection83valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (485+t.val) = true := by decide +kernel
theorem projection83valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (501+t.val) = true := by decide +kernel
theorem projection83valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (517+t.val) = true := by decide +kernel
theorem projection83valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (533+t.val) = true := by decide +kernel
theorem projection83valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (549+t.val) = true := by decide +kernel
theorem projection83valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (565+t.val) = true := by decide +kernel
end Smale7.C07

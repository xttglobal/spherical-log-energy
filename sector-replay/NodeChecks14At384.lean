/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots14
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection14valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap14 (453+t.val) = true := by decide +kernel
theorem projection14valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap14 (469+t.val) = true := by decide +kernel
theorem projection14valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap14 (485+t.val) = true := by decide +kernel
theorem projection14valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap14 (501+t.val) = true := by decide +kernel
theorem projection14valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap14 (517+t.val) = true := by decide +kernel
theorem projection14valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap14 (533+t.val) = true := by decide +kernel
theorem projection14valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap14 (549+t.val) = true := by decide +kernel
theorem projection14valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap14 (565+t.val) = true := by decide +kernel
end Smale7.C07

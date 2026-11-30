/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots2
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection2valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (453+t.val) = true := by decide +kernel
theorem projection2valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (469+t.val) = true := by decide +kernel
theorem projection2valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (485+t.val) = true := by decide +kernel
theorem projection2valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (501+t.val) = true := by decide +kernel
theorem projection2valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (517+t.val) = true := by decide +kernel
theorem projection2valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (533+t.val) = true := by decide +kernel
theorem projection2valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (549+t.val) = true := by decide +kernel
theorem projection2valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (565+t.val) = true := by decide +kernel
end Smale7.C07

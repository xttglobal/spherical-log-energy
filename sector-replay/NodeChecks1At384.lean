/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots1
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection1valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (453+t.val) = true := by decide +kernel
theorem projection1valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (469+t.val) = true := by decide +kernel
theorem projection1valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (485+t.val) = true := by decide +kernel
theorem projection1valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (501+t.val) = true := by decide +kernel
theorem projection1valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (517+t.val) = true := by decide +kernel
theorem projection1valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (533+t.val) = true := by decide +kernel
theorem projection1valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (549+t.val) = true := by decide +kernel
theorem projection1valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (565+t.val) = true := by decide +kernel
end Smale7.C07

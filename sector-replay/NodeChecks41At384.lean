/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots41
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection41valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap41 (453+t.val) = true := by decide +kernel
theorem projection41valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap41 (469+t.val) = true := by decide +kernel
theorem projection41valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap41 (485+t.val) = true := by decide +kernel
theorem projection41valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap41 (501+t.val) = true := by decide +kernel
theorem projection41valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap41 (517+t.val) = true := by decide +kernel
theorem projection41valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap41 (533+t.val) = true := by decide +kernel
theorem projection41valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap41 (549+t.val) = true := by decide +kernel
theorem projection41valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap41 (565+t.val) = true := by decide +kernel
end Smale7.C07

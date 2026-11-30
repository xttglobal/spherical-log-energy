/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots19
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection19valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (453+t.val) = true := by decide +kernel
theorem projection19valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (469+t.val) = true := by decide +kernel
theorem projection19valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (485+t.val) = true := by decide +kernel
theorem projection19valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (501+t.val) = true := by decide +kernel
theorem projection19valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (517+t.val) = true := by decide +kernel
theorem projection19valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (533+t.val) = true := by decide +kernel
theorem projection19valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (549+t.val) = true := by decide +kernel
theorem projection19valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (565+t.val) = true := by decide +kernel
end Smale7.C07

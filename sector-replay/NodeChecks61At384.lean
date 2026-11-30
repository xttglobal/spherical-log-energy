/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots61
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection61valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (453+t.val) = true := by decide +kernel
theorem projection61valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (469+t.val) = true := by decide +kernel
theorem projection61valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (485+t.val) = true := by decide +kernel
theorem projection61valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (501+t.val) = true := by decide +kernel
theorem projection61valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (517+t.val) = true := by decide +kernel
theorem projection61valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (533+t.val) = true := by decide +kernel
theorem projection61valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (549+t.val) = true := by decide +kernel
theorem projection61valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (565+t.val) = true := by decide +kernel
end Smale7.C07

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots7
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection7valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (453+t.val) = true := by decide +kernel
theorem projection7valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (469+t.val) = true := by decide +kernel
theorem projection7valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (485+t.val) = true := by decide +kernel
theorem projection7valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (501+t.val) = true := by decide +kernel
theorem projection7valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (517+t.val) = true := by decide +kernel
theorem projection7valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (533+t.val) = true := by decide +kernel
theorem projection7valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (549+t.val) = true := by decide +kernel
theorem projection7valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (565+t.val) = true := by decide +kernel
end Smale7.C07

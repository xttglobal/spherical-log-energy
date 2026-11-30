/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots84
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection84valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (453+t.val) = true := by decide +kernel
theorem projection84valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (469+t.val) = true := by decide +kernel
theorem projection84valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (485+t.val) = true := by decide +kernel
theorem projection84valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (501+t.val) = true := by decide +kernel
theorem projection84valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (517+t.val) = true := by decide +kernel
theorem projection84valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (533+t.val) = true := by decide +kernel
theorem projection84valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (549+t.val) = true := by decide +kernel
theorem projection84valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (565+t.val) = true := by decide +kernel
end Smale7.C07

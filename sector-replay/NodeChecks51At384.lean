/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots51
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection51valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap51 (453+t.val) = true := by decide +kernel
theorem projection51valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap51 (469+t.val) = true := by decide +kernel
theorem projection51valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap51 (485+t.val) = true := by decide +kernel
theorem projection51valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap51 (501+t.val) = true := by decide +kernel
theorem projection51valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap51 (517+t.val) = true := by decide +kernel
theorem projection51valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap51 (533+t.val) = true := by decide +kernel
theorem projection51valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap51 (549+t.val) = true := by decide +kernel
theorem projection51valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap51 (565+t.val) = true := by decide +kernel
end Smale7.C07

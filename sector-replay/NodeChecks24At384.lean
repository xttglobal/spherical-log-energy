/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots24
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection24valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (453+t.val) = true := by decide +kernel
theorem projection24valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (469+t.val) = true := by decide +kernel
theorem projection24valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (485+t.val) = true := by decide +kernel
theorem projection24valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (501+t.val) = true := by decide +kernel
theorem projection24valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (517+t.val) = true := by decide +kernel
theorem projection24valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (533+t.val) = true := by decide +kernel
theorem projection24valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (549+t.val) = true := by decide +kernel
theorem projection24valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (565+t.val) = true := by decide +kernel
end Smale7.C07

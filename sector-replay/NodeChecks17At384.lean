/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots17
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection17valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap17 (453+t.val) = true := by decide +kernel
theorem projection17valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap17 (469+t.val) = true := by decide +kernel
theorem projection17valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap17 (485+t.val) = true := by decide +kernel
theorem projection17valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap17 (501+t.val) = true := by decide +kernel
theorem projection17valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap17 (517+t.val) = true := by decide +kernel
theorem projection17valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap17 (533+t.val) = true := by decide +kernel
theorem projection17valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap17 (549+t.val) = true := by decide +kernel
theorem projection17valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap17 (565+t.val) = true := by decide +kernel
end Smale7.C07

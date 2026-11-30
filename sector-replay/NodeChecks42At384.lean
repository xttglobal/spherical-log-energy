/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots42
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection42valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (453+t.val) = true := by decide +kernel
theorem projection42valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (469+t.val) = true := by decide +kernel
theorem projection42valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (485+t.val) = true := by decide +kernel
theorem projection42valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (501+t.val) = true := by decide +kernel
theorem projection42valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (517+t.val) = true := by decide +kernel
theorem projection42valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (533+t.val) = true := by decide +kernel
theorem projection42valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (549+t.val) = true := by decide +kernel
theorem projection42valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (565+t.val) = true := by decide +kernel
end Smale7.C07

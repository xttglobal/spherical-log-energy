/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots18
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection18valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap18 (453+t.val) = true := by decide +kernel
theorem projection18valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap18 (469+t.val) = true := by decide +kernel
theorem projection18valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap18 (485+t.val) = true := by decide +kernel
theorem projection18valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap18 (501+t.val) = true := by decide +kernel
theorem projection18valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap18 (517+t.val) = true := by decide +kernel
theorem projection18valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap18 (533+t.val) = true := by decide +kernel
theorem projection18valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap18 (549+t.val) = true := by decide +kernel
theorem projection18valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap18 (565+t.val) = true := by decide +kernel
end Smale7.C07

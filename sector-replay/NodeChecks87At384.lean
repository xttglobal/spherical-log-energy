/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots87
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection87valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap87 (453+t.val) = true := by decide +kernel
theorem projection87valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap87 (469+t.val) = true := by decide +kernel
theorem projection87valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap87 (485+t.val) = true := by decide +kernel
theorem projection87valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap87 (501+t.val) = true := by decide +kernel
theorem projection87valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap87 (517+t.val) = true := by decide +kernel
theorem projection87valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap87 (533+t.val) = true := by decide +kernel
theorem projection87valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap87 (549+t.val) = true := by decide +kernel
theorem projection87valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap87 (565+t.val) = true := by decide +kernel
end Smale7.C07

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots10
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection10valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (453+t.val) = true := by decide +kernel
theorem projection10valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (469+t.val) = true := by decide +kernel
theorem projection10valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (485+t.val) = true := by decide +kernel
theorem projection10valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (501+t.val) = true := by decide +kernel
theorem projection10valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (517+t.val) = true := by decide +kernel
theorem projection10valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (533+t.val) = true := by decide +kernel
theorem projection10valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (549+t.val) = true := by decide +kernel
theorem projection10valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (565+t.val) = true := by decide +kernel
end Smale7.C07

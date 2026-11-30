/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots21
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection21valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap21 (453+t.val) = true := by decide +kernel
theorem projection21valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap21 (469+t.val) = true := by decide +kernel
theorem projection21valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap21 (485+t.val) = true := by decide +kernel
theorem projection21valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap21 (501+t.val) = true := by decide +kernel
theorem projection21valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap21 (517+t.val) = true := by decide +kernel
theorem projection21valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap21 (533+t.val) = true := by decide +kernel
theorem projection21valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap21 (549+t.val) = true := by decide +kernel
theorem projection21valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap21 (565+t.val) = true := by decide +kernel
end Smale7.C07

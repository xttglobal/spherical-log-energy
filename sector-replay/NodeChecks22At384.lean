/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots22
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection22valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap22 (453+t.val) = true := by decide +kernel
theorem projection22valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap22 (469+t.val) = true := by decide +kernel
theorem projection22valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap22 (485+t.val) = true := by decide +kernel
theorem projection22valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap22 (501+t.val) = true := by decide +kernel
theorem projection22valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap22 (517+t.val) = true := by decide +kernel
theorem projection22valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap22 (533+t.val) = true := by decide +kernel
theorem projection22valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap22 (549+t.val) = true := by decide +kernel
theorem projection22valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap22 (565+t.val) = true := by decide +kernel
end Smale7.C07

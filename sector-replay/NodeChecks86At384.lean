/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots86
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection86valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (453+t.val) = true := by decide +kernel
theorem projection86valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (469+t.val) = true := by decide +kernel
theorem projection86valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (485+t.val) = true := by decide +kernel
theorem projection86valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (501+t.val) = true := by decide +kernel
theorem projection86valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (517+t.val) = true := by decide +kernel
theorem projection86valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (533+t.val) = true := by decide +kernel
theorem projection86valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (549+t.val) = true := by decide +kernel
theorem projection86valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (565+t.val) = true := by decide +kernel
end Smale7.C07

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots5
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection5valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap5 (453+t.val) = true := by decide +kernel
theorem projection5valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap5 (469+t.val) = true := by decide +kernel
theorem projection5valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap5 (485+t.val) = true := by decide +kernel
theorem projection5valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap5 (501+t.val) = true := by decide +kernel
theorem projection5valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap5 (517+t.val) = true := by decide +kernel
theorem projection5valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap5 (533+t.val) = true := by decide +kernel
theorem projection5valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap5 (549+t.val) = true := by decide +kernel
theorem projection5valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap5 (565+t.val) = true := by decide +kernel
end Smale7.C07

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots74
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection74valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap74 (453+t.val) = true := by decide +kernel
theorem projection74valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap74 (469+t.val) = true := by decide +kernel
theorem projection74valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap74 (485+t.val) = true := by decide +kernel
theorem projection74valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap74 (501+t.val) = true := by decide +kernel
theorem projection74valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap74 (517+t.val) = true := by decide +kernel
theorem projection74valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap74 (533+t.val) = true := by decide +kernel
theorem projection74valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap74 (549+t.val) = true := by decide +kernel
theorem projection74valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap74 (565+t.val) = true := by decide +kernel
end Smale7.C07

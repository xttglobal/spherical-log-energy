/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots45
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection45valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap45 (453+t.val) = true := by decide +kernel
theorem projection45valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap45 (469+t.val) = true := by decide +kernel
theorem projection45valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap45 (485+t.val) = true := by decide +kernel
theorem projection45valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap45 (501+t.val) = true := by decide +kernel
theorem projection45valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap45 (517+t.val) = true := by decide +kernel
theorem projection45valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap45 (533+t.val) = true := by decide +kernel
theorem projection45valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap45 (549+t.val) = true := by decide +kernel
theorem projection45valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap45 (565+t.val) = true := by decide +kernel
end Smale7.C07

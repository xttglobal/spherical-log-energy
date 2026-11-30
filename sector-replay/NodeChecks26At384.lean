/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots26
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection26valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap26 (453+t.val) = true := by decide +kernel
theorem projection26valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap26 (469+t.val) = true := by decide +kernel
theorem projection26valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap26 (485+t.val) = true := by decide +kernel
theorem projection26valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap26 (501+t.val) = true := by decide +kernel
theorem projection26valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap26 (517+t.val) = true := by decide +kernel
theorem projection26valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap26 (533+t.val) = true := by decide +kernel
theorem projection26valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap26 (549+t.val) = true := by decide +kernel
theorem projection26valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap26 (565+t.val) = true := by decide +kernel
end Smale7.C07

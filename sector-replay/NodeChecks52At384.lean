/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots52
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection52valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap52 (453+t.val) = true := by decide +kernel
theorem projection52valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap52 (469+t.val) = true := by decide +kernel
theorem projection52valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap52 (485+t.val) = true := by decide +kernel
theorem projection52valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap52 (501+t.val) = true := by decide +kernel
theorem projection52valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap52 (517+t.val) = true := by decide +kernel
theorem projection52valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap52 (533+t.val) = true := by decide +kernel
theorem projection52valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap52 (549+t.val) = true := by decide +kernel
theorem projection52valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap52 (565+t.val) = true := by decide +kernel
end Smale7.C07

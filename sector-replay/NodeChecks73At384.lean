/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots73
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection73valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap73 (453+t.val) = true := by decide +kernel
theorem projection73valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap73 (469+t.val) = true := by decide +kernel
theorem projection73valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap73 (485+t.val) = true := by decide +kernel
theorem projection73valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap73 (501+t.val) = true := by decide +kernel
theorem projection73valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap73 (517+t.val) = true := by decide +kernel
theorem projection73valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap73 (533+t.val) = true := by decide +kernel
theorem projection73valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap73 (549+t.val) = true := by decide +kernel
theorem projection73valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap73 (565+t.val) = true := by decide +kernel
end Smale7.C07

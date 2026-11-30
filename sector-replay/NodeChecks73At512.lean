/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots73
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection73valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap73 (581+t.val) = true := by decide +kernel
theorem projection73valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap73 (597+t.val) = true := by decide +kernel
theorem projection73valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap73 (613+t.val) = true := by decide +kernel
theorem projection73valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap73 (629+t.val) = true := by decide +kernel
theorem projection73valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap73 (645+t.val) = true := by decide +kernel
theorem projection73valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap73 (661+t.val) = true := by decide +kernel
theorem projection73valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap73 (677+t.val) = true := by decide +kernel
theorem projection73valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap73 (693+t.val) = true := by decide +kernel
end Smale7.C07

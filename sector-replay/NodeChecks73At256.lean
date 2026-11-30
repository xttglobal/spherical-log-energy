/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots73
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection73valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap73 (325+t.val) = true := by decide +kernel
theorem projection73valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap73 (341+t.val) = true := by decide +kernel
theorem projection73valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap73 (357+t.val) = true := by decide +kernel
theorem projection73valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap73 (373+t.val) = true := by decide +kernel
theorem projection73valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap73 (389+t.val) = true := by decide +kernel
theorem projection73valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap73 (405+t.val) = true := by decide +kernel
theorem projection73valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap73 (421+t.val) = true := by decide +kernel
theorem projection73valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap73 (437+t.val) = true := by decide +kernel
end Smale7.C07

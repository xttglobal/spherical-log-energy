/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots73
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection73valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap73 (197+t.val) = true := by decide +kernel
theorem projection73valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap73 (213+t.val) = true := by decide +kernel
theorem projection73valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap73 (229+t.val) = true := by decide +kernel
theorem projection73valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap73 (245+t.val) = true := by decide +kernel
theorem projection73valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap73 (261+t.val) = true := by decide +kernel
theorem projection73valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap73 (277+t.val) = true := by decide +kernel
theorem projection73valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap73 (293+t.val) = true := by decide +kernel
theorem projection73valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap73 (309+t.val) = true := by decide +kernel
end Smale7.C07

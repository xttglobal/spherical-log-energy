/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots73
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection73valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap73 (69+t.val) = true := by decide +kernel
theorem projection73valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap73 (85+t.val) = true := by decide +kernel
theorem projection73valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap73 (101+t.val) = true := by decide +kernel
theorem projection73valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap73 (117+t.val) = true := by decide +kernel
theorem projection73valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap73 (133+t.val) = true := by decide +kernel
theorem projection73valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap73 (149+t.val) = true := by decide +kernel
theorem projection73valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap73 (165+t.val) = true := by decide +kernel
theorem projection73valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap73 (181+t.val) = true := by decide +kernel
end Smale7.C07

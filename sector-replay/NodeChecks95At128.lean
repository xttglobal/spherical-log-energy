/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots95
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection95valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (197+t.val) = true := by decide +kernel
theorem projection95valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (213+t.val) = true := by decide +kernel
theorem projection95valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (229+t.val) = true := by decide +kernel
theorem projection95valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (245+t.val) = true := by decide +kernel
theorem projection95valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (261+t.val) = true := by decide +kernel
theorem projection95valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (277+t.val) = true := by decide +kernel
theorem projection95valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (293+t.val) = true := by decide +kernel
theorem projection95valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (309+t.val) = true := by decide +kernel
end Smale7.C07

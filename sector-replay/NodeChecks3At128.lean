/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots3
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection3valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (197+t.val) = true := by decide +kernel
theorem projection3valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (213+t.val) = true := by decide +kernel
theorem projection3valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (229+t.val) = true := by decide +kernel
theorem projection3valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (245+t.val) = true := by decide +kernel
theorem projection3valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (261+t.val) = true := by decide +kernel
theorem projection3valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (277+t.val) = true := by decide +kernel
theorem projection3valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (293+t.val) = true := by decide +kernel
theorem projection3valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (309+t.val) = true := by decide +kernel
end Smale7.C07

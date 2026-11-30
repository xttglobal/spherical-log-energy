/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots64
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection64valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (197+t.val) = true := by decide +kernel
theorem projection64valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (213+t.val) = true := by decide +kernel
theorem projection64valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (229+t.val) = true := by decide +kernel
theorem projection64valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (245+t.val) = true := by decide +kernel
theorem projection64valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (261+t.val) = true := by decide +kernel
theorem projection64valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (277+t.val) = true := by decide +kernel
theorem projection64valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (293+t.val) = true := by decide +kernel
theorem projection64valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (309+t.val) = true := by decide +kernel
end Smale7.C07

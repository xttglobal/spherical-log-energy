/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots81
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection81valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap81 (197+t.val) = true := by decide +kernel
theorem projection81valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap81 (213+t.val) = true := by decide +kernel
theorem projection81valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap81 (229+t.val) = true := by decide +kernel
theorem projection81valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap81 (245+t.val) = true := by decide +kernel
theorem projection81valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap81 (261+t.val) = true := by decide +kernel
theorem projection81valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap81 (277+t.val) = true := by decide +kernel
theorem projection81valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap81 (293+t.val) = true := by decide +kernel
theorem projection81valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap81 (309+t.val) = true := by decide +kernel
end Smale7.C07

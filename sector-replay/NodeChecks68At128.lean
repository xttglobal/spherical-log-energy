/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots68
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection68valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (197+t.val) = true := by decide +kernel
theorem projection68valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (213+t.val) = true := by decide +kernel
theorem projection68valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (229+t.val) = true := by decide +kernel
theorem projection68valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (245+t.val) = true := by decide +kernel
theorem projection68valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (261+t.val) = true := by decide +kernel
theorem projection68valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (277+t.val) = true := by decide +kernel
theorem projection68valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (293+t.val) = true := by decide +kernel
theorem projection68valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (309+t.val) = true := by decide +kernel
end Smale7.C07

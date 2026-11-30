/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots68
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection68valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (69+t.val) = true := by decide +kernel
theorem projection68valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (85+t.val) = true := by decide +kernel
theorem projection68valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (101+t.val) = true := by decide +kernel
theorem projection68valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (117+t.val) = true := by decide +kernel
theorem projection68valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (133+t.val) = true := by decide +kernel
theorem projection68valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (149+t.val) = true := by decide +kernel
theorem projection68valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (165+t.val) = true := by decide +kernel
theorem projection68valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (181+t.val) = true := by decide +kernel
end Smale7.C07

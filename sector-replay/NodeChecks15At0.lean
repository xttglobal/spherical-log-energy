/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots15
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection15valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (69+t.val) = true := by decide +kernel
theorem projection15valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (85+t.val) = true := by decide +kernel
theorem projection15valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (101+t.val) = true := by decide +kernel
theorem projection15valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (117+t.val) = true := by decide +kernel
theorem projection15valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (133+t.val) = true := by decide +kernel
theorem projection15valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (149+t.val) = true := by decide +kernel
theorem projection15valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (165+t.val) = true := by decide +kernel
theorem projection15valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (181+t.val) = true := by decide +kernel
end Smale7.C07

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots64
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection64valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (69+t.val) = true := by decide +kernel
theorem projection64valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (85+t.val) = true := by decide +kernel
theorem projection64valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (101+t.val) = true := by decide +kernel
theorem projection64valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (117+t.val) = true := by decide +kernel
theorem projection64valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (133+t.val) = true := by decide +kernel
theorem projection64valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (149+t.val) = true := by decide +kernel
theorem projection64valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (165+t.val) = true := by decide +kernel
theorem projection64valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (181+t.val) = true := by decide +kernel
end Smale7.C07

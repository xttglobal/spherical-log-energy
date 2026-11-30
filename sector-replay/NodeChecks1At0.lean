/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots1
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection1valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (69+t.val) = true := by decide +kernel
theorem projection1valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (85+t.val) = true := by decide +kernel
theorem projection1valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (101+t.val) = true := by decide +kernel
theorem projection1valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (117+t.val) = true := by decide +kernel
theorem projection1valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (133+t.val) = true := by decide +kernel
theorem projection1valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (149+t.val) = true := by decide +kernel
theorem projection1valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (165+t.val) = true := by decide +kernel
theorem projection1valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (181+t.val) = true := by decide +kernel
end Smale7.C07

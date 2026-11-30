/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots2
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection2valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (69+t.val) = true := by decide +kernel
theorem projection2valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (85+t.val) = true := by decide +kernel
theorem projection2valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (101+t.val) = true := by decide +kernel
theorem projection2valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (117+t.val) = true := by decide +kernel
theorem projection2valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (133+t.val) = true := by decide +kernel
theorem projection2valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (149+t.val) = true := by decide +kernel
theorem projection2valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (165+t.val) = true := by decide +kernel
theorem projection2valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (181+t.val) = true := by decide +kernel
end Smale7.C07

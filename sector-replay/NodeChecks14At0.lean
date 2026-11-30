/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots14
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection14valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap14 (69+t.val) = true := by decide +kernel
theorem projection14valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap14 (85+t.val) = true := by decide +kernel
theorem projection14valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap14 (101+t.val) = true := by decide +kernel
theorem projection14valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap14 (117+t.val) = true := by decide +kernel
theorem projection14valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap14 (133+t.val) = true := by decide +kernel
theorem projection14valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap14 (149+t.val) = true := by decide +kernel
theorem projection14valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap14 (165+t.val) = true := by decide +kernel
theorem projection14valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap14 (181+t.val) = true := by decide +kernel
end Smale7.C07

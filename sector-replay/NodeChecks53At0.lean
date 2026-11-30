/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots53
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection53valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap53 (69+t.val) = true := by decide +kernel
theorem projection53valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap53 (85+t.val) = true := by decide +kernel
theorem projection53valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap53 (101+t.val) = true := by decide +kernel
theorem projection53valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap53 (117+t.val) = true := by decide +kernel
theorem projection53valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap53 (133+t.val) = true := by decide +kernel
theorem projection53valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap53 (149+t.val) = true := by decide +kernel
theorem projection53valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap53 (165+t.val) = true := by decide +kernel
theorem projection53valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap53 (181+t.val) = true := by decide +kernel
end Smale7.C07

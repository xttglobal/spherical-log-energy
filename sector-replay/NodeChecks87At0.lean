/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots87
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection87valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap87 (69+t.val) = true := by decide +kernel
theorem projection87valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap87 (85+t.val) = true := by decide +kernel
theorem projection87valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap87 (101+t.val) = true := by decide +kernel
theorem projection87valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap87 (117+t.val) = true := by decide +kernel
theorem projection87valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap87 (133+t.val) = true := by decide +kernel
theorem projection87valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap87 (149+t.val) = true := by decide +kernel
theorem projection87valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap87 (165+t.val) = true := by decide +kernel
theorem projection87valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap87 (181+t.val) = true := by decide +kernel
end Smale7.C07

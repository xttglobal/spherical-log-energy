/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots41
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection41valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap41 (69+t.val) = true := by decide +kernel
theorem projection41valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap41 (85+t.val) = true := by decide +kernel
theorem projection41valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap41 (101+t.val) = true := by decide +kernel
theorem projection41valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap41 (117+t.val) = true := by decide +kernel
theorem projection41valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap41 (133+t.val) = true := by decide +kernel
theorem projection41valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap41 (149+t.val) = true := by decide +kernel
theorem projection41valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap41 (165+t.val) = true := by decide +kernel
theorem projection41valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap41 (181+t.val) = true := by decide +kernel
end Smale7.C07

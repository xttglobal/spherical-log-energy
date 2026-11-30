/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots83
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection83valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (69+t.val) = true := by decide +kernel
theorem projection83valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (85+t.val) = true := by decide +kernel
theorem projection83valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (101+t.val) = true := by decide +kernel
theorem projection83valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (117+t.val) = true := by decide +kernel
theorem projection83valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (133+t.val) = true := by decide +kernel
theorem projection83valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (149+t.val) = true := by decide +kernel
theorem projection83valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (165+t.val) = true := by decide +kernel
theorem projection83valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (181+t.val) = true := by decide +kernel
end Smale7.C07

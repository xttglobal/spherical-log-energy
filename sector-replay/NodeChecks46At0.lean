/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots46
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection46valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap46 (69+t.val) = true := by decide +kernel
theorem projection46valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap46 (85+t.val) = true := by decide +kernel
theorem projection46valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap46 (101+t.val) = true := by decide +kernel
theorem projection46valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap46 (117+t.val) = true := by decide +kernel
theorem projection46valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap46 (133+t.val) = true := by decide +kernel
theorem projection46valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap46 (149+t.val) = true := by decide +kernel
theorem projection46valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap46 (165+t.val) = true := by decide +kernel
theorem projection46valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap46 (181+t.val) = true := by decide +kernel
end Smale7.C07

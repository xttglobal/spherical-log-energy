/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots58
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection58valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap58 (69+t.val) = true := by decide +kernel
theorem projection58valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap58 (85+t.val) = true := by decide +kernel
theorem projection58valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap58 (101+t.val) = true := by decide +kernel
theorem projection58valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap58 (117+t.val) = true := by decide +kernel
theorem projection58valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap58 (133+t.val) = true := by decide +kernel
theorem projection58valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap58 (149+t.val) = true := by decide +kernel
theorem projection58valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap58 (165+t.val) = true := by decide +kernel
theorem projection58valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap58 (181+t.val) = true := by decide +kernel
end Smale7.C07

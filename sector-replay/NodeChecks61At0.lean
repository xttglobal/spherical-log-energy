/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots61
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection61valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (69+t.val) = true := by decide +kernel
theorem projection61valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (85+t.val) = true := by decide +kernel
theorem projection61valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (101+t.val) = true := by decide +kernel
theorem projection61valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (117+t.val) = true := by decide +kernel
theorem projection61valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (133+t.val) = true := by decide +kernel
theorem projection61valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (149+t.val) = true := by decide +kernel
theorem projection61valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (165+t.val) = true := by decide +kernel
theorem projection61valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (181+t.val) = true := by decide +kernel
end Smale7.C07

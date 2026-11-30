/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots39
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection39valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap39 (69+t.val) = true := by decide +kernel
theorem projection39valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap39 (85+t.val) = true := by decide +kernel
theorem projection39valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap39 (101+t.val) = true := by decide +kernel
theorem projection39valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap39 (117+t.val) = true := by decide +kernel
theorem projection39valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap39 (133+t.val) = true := by decide +kernel
theorem projection39valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap39 (149+t.val) = true := by decide +kernel
theorem projection39valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap39 (165+t.val) = true := by decide +kernel
theorem projection39valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap39 (181+t.val) = true := by decide +kernel
end Smale7.C07

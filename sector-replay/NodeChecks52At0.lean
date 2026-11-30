/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots52
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection52valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap52 (69+t.val) = true := by decide +kernel
theorem projection52valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap52 (85+t.val) = true := by decide +kernel
theorem projection52valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap52 (101+t.val) = true := by decide +kernel
theorem projection52valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap52 (117+t.val) = true := by decide +kernel
theorem projection52valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap52 (133+t.val) = true := by decide +kernel
theorem projection52valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap52 (149+t.val) = true := by decide +kernel
theorem projection52valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap52 (165+t.val) = true := by decide +kernel
theorem projection52valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap52 (181+t.val) = true := by decide +kernel
end Smale7.C07

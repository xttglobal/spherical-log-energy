/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots26
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection26valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap26 (69+t.val) = true := by decide +kernel
theorem projection26valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap26 (85+t.val) = true := by decide +kernel
theorem projection26valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap26 (101+t.val) = true := by decide +kernel
theorem projection26valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap26 (117+t.val) = true := by decide +kernel
theorem projection26valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap26 (133+t.val) = true := by decide +kernel
theorem projection26valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap26 (149+t.val) = true := by decide +kernel
theorem projection26valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap26 (165+t.val) = true := by decide +kernel
theorem projection26valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap26 (181+t.val) = true := by decide +kernel
end Smale7.C07

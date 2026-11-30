/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots5
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection5valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap5 (69+t.val) = true := by decide +kernel
theorem projection5valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap5 (85+t.val) = true := by decide +kernel
theorem projection5valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap5 (101+t.val) = true := by decide +kernel
theorem projection5valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap5 (117+t.val) = true := by decide +kernel
theorem projection5valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap5 (133+t.val) = true := by decide +kernel
theorem projection5valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap5 (149+t.val) = true := by decide +kernel
theorem projection5valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap5 (165+t.val) = true := by decide +kernel
theorem projection5valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap5 (181+t.val) = true := by decide +kernel
end Smale7.C07

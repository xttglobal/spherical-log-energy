/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots50
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection50valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (69+t.val) = true := by decide +kernel
theorem projection50valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (85+t.val) = true := by decide +kernel
theorem projection50valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (101+t.val) = true := by decide +kernel
theorem projection50valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (117+t.val) = true := by decide +kernel
theorem projection50valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (133+t.val) = true := by decide +kernel
theorem projection50valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (149+t.val) = true := by decide +kernel
theorem projection50valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (165+t.val) = true := by decide +kernel
theorem projection50valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (181+t.val) = true := by decide +kernel
end Smale7.C07

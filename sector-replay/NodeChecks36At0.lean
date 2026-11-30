/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots36
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection36valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap36 (69+t.val) = true := by decide +kernel
theorem projection36valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap36 (85+t.val) = true := by decide +kernel
theorem projection36valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap36 (101+t.val) = true := by decide +kernel
theorem projection36valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap36 (117+t.val) = true := by decide +kernel
theorem projection36valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap36 (133+t.val) = true := by decide +kernel
theorem projection36valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap36 (149+t.val) = true := by decide +kernel
theorem projection36valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap36 (165+t.val) = true := by decide +kernel
theorem projection36valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap36 (181+t.val) = true := by decide +kernel
end Smale7.C07

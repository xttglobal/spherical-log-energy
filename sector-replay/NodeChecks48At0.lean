/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots48
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection48valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (69+t.val) = true := by decide +kernel
theorem projection48valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (85+t.val) = true := by decide +kernel
theorem projection48valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (101+t.val) = true := by decide +kernel
theorem projection48valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (117+t.val) = true := by decide +kernel
theorem projection48valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (133+t.val) = true := by decide +kernel
theorem projection48valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (149+t.val) = true := by decide +kernel
theorem projection48valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (165+t.val) = true := by decide +kernel
theorem projection48valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (181+t.val) = true := by decide +kernel
end Smale7.C07

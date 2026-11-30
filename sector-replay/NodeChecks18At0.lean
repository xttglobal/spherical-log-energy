/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots18
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection18valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap18 (69+t.val) = true := by decide +kernel
theorem projection18valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap18 (85+t.val) = true := by decide +kernel
theorem projection18valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap18 (101+t.val) = true := by decide +kernel
theorem projection18valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap18 (117+t.val) = true := by decide +kernel
theorem projection18valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap18 (133+t.val) = true := by decide +kernel
theorem projection18valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap18 (149+t.val) = true := by decide +kernel
theorem projection18valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap18 (165+t.val) = true := by decide +kernel
theorem projection18valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap18 (181+t.val) = true := by decide +kernel
end Smale7.C07

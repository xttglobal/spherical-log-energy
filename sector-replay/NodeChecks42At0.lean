/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots42
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection42valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (69+t.val) = true := by decide +kernel
theorem projection42valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (85+t.val) = true := by decide +kernel
theorem projection42valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (101+t.val) = true := by decide +kernel
theorem projection42valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (117+t.val) = true := by decide +kernel
theorem projection42valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (133+t.val) = true := by decide +kernel
theorem projection42valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (149+t.val) = true := by decide +kernel
theorem projection42valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (165+t.val) = true := by decide +kernel
theorem projection42valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (181+t.val) = true := by decide +kernel
end Smale7.C07

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots17
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection17valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap17 (69+t.val) = true := by decide +kernel
theorem projection17valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap17 (85+t.val) = true := by decide +kernel
theorem projection17valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap17 (101+t.val) = true := by decide +kernel
theorem projection17valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap17 (117+t.val) = true := by decide +kernel
theorem projection17valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap17 (133+t.val) = true := by decide +kernel
theorem projection17valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap17 (149+t.val) = true := by decide +kernel
theorem projection17valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap17 (165+t.val) = true := by decide +kernel
theorem projection17valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap17 (181+t.val) = true := by decide +kernel
end Smale7.C07

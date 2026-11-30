/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots91
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection91valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap91 (69+t.val) = true := by decide +kernel
theorem projection91valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap91 (85+t.val) = true := by decide +kernel
theorem projection91valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap91 (101+t.val) = true := by decide +kernel
theorem projection91valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap91 (117+t.val) = true := by decide +kernel
theorem projection91valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap91 (133+t.val) = true := by decide +kernel
theorem projection91valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap91 (149+t.val) = true := by decide +kernel
theorem projection91valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap91 (165+t.val) = true := by decide +kernel
theorem projection91valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap91 (181+t.val) = true := by decide +kernel
end Smale7.C07

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots10
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection10valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (69+t.val) = true := by decide +kernel
theorem projection10valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (85+t.val) = true := by decide +kernel
theorem projection10valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (101+t.val) = true := by decide +kernel
theorem projection10valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (117+t.val) = true := by decide +kernel
theorem projection10valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (133+t.val) = true := by decide +kernel
theorem projection10valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (149+t.val) = true := by decide +kernel
theorem projection10valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (165+t.val) = true := by decide +kernel
theorem projection10valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (181+t.val) = true := by decide +kernel
end Smale7.C07

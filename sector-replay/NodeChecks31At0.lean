/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots31
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection31valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap31 (69+t.val) = true := by decide +kernel
theorem projection31valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap31 (85+t.val) = true := by decide +kernel
theorem projection31valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap31 (101+t.val) = true := by decide +kernel
theorem projection31valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap31 (117+t.val) = true := by decide +kernel
theorem projection31valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap31 (133+t.val) = true := by decide +kernel
theorem projection31valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap31 (149+t.val) = true := by decide +kernel
theorem projection31valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap31 (165+t.val) = true := by decide +kernel
theorem projection31valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap31 (181+t.val) = true := by decide +kernel
end Smale7.C07

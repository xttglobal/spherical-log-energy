/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots75
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection75valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (69+t.val) = true := by decide +kernel
theorem projection75valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (85+t.val) = true := by decide +kernel
theorem projection75valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (101+t.val) = true := by decide +kernel
theorem projection75valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (117+t.val) = true := by decide +kernel
theorem projection75valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (133+t.val) = true := by decide +kernel
theorem projection75valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (149+t.val) = true := by decide +kernel
theorem projection75valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (165+t.val) = true := by decide +kernel
theorem projection75valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (181+t.val) = true := by decide +kernel
end Smale7.C07

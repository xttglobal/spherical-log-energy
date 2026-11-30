/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots74
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection74valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap74 (69+t.val) = true := by decide +kernel
theorem projection74valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap74 (85+t.val) = true := by decide +kernel
theorem projection74valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap74 (101+t.val) = true := by decide +kernel
theorem projection74valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap74 (117+t.val) = true := by decide +kernel
theorem projection74valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap74 (133+t.val) = true := by decide +kernel
theorem projection74valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap74 (149+t.val) = true := by decide +kernel
theorem projection74valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap74 (165+t.val) = true := by decide +kernel
theorem projection74valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap74 (181+t.val) = true := by decide +kernel
end Smale7.C07

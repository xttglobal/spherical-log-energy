/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots20
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection20valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap20 (69+t.val) = true := by decide +kernel
theorem projection20valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap20 (85+t.val) = true := by decide +kernel
theorem projection20valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap20 (101+t.val) = true := by decide +kernel
theorem projection20valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap20 (117+t.val) = true := by decide +kernel
theorem projection20valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap20 (133+t.val) = true := by decide +kernel
theorem projection20valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap20 (149+t.val) = true := by decide +kernel
theorem projection20valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap20 (165+t.val) = true := by decide +kernel
theorem projection20valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap20 (181+t.val) = true := by decide +kernel
end Smale7.C07

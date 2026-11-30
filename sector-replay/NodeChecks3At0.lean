/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots3
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection3valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (69+t.val) = true := by decide +kernel
theorem projection3valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (85+t.val) = true := by decide +kernel
theorem projection3valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (101+t.val) = true := by decide +kernel
theorem projection3valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (117+t.val) = true := by decide +kernel
theorem projection3valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (133+t.val) = true := by decide +kernel
theorem projection3valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (149+t.val) = true := by decide +kernel
theorem projection3valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (165+t.val) = true := by decide +kernel
theorem projection3valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (181+t.val) = true := by decide +kernel
end Smale7.C07

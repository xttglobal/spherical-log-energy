/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots43
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection43valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap43 (69+t.val) = true := by decide +kernel
theorem projection43valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap43 (85+t.val) = true := by decide +kernel
theorem projection43valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap43 (101+t.val) = true := by decide +kernel
theorem projection43valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap43 (117+t.val) = true := by decide +kernel
theorem projection43valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap43 (133+t.val) = true := by decide +kernel
theorem projection43valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap43 (149+t.val) = true := by decide +kernel
theorem projection43valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap43 (165+t.val) = true := by decide +kernel
theorem projection43valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap43 (181+t.val) = true := by decide +kernel
end Smale7.C07

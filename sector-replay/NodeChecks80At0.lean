/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots80
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection80valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (69+t.val) = true := by decide +kernel
theorem projection80valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (85+t.val) = true := by decide +kernel
theorem projection80valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (101+t.val) = true := by decide +kernel
theorem projection80valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (117+t.val) = true := by decide +kernel
theorem projection80valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (133+t.val) = true := by decide +kernel
theorem projection80valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (149+t.val) = true := by decide +kernel
theorem projection80valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (165+t.val) = true := by decide +kernel
theorem projection80valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (181+t.val) = true := by decide +kernel
end Smale7.C07

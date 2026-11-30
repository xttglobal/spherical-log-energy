/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots70
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection70valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (69+t.val) = true := by decide +kernel
theorem projection70valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (85+t.val) = true := by decide +kernel
theorem projection70valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (101+t.val) = true := by decide +kernel
theorem projection70valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (117+t.val) = true := by decide +kernel
theorem projection70valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (133+t.val) = true := by decide +kernel
theorem projection70valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (149+t.val) = true := by decide +kernel
theorem projection70valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (165+t.val) = true := by decide +kernel
theorem projection70valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (181+t.val) = true := by decide +kernel
end Smale7.C07

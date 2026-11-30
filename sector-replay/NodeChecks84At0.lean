/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots84
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection84valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (69+t.val) = true := by decide +kernel
theorem projection84valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (85+t.val) = true := by decide +kernel
theorem projection84valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (101+t.val) = true := by decide +kernel
theorem projection84valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (117+t.val) = true := by decide +kernel
theorem projection84valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (133+t.val) = true := by decide +kernel
theorem projection84valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (149+t.val) = true := by decide +kernel
theorem projection84valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (165+t.val) = true := by decide +kernel
theorem projection84valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (181+t.val) = true := by decide +kernel
end Smale7.C07

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots6
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection6valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap6 (69+t.val) = true := by decide +kernel
theorem projection6valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap6 (85+t.val) = true := by decide +kernel
theorem projection6valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap6 (101+t.val) = true := by decide +kernel
theorem projection6valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap6 (117+t.val) = true := by decide +kernel
theorem projection6valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap6 (133+t.val) = true := by decide +kernel
theorem projection6valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap6 (149+t.val) = true := by decide +kernel
theorem projection6valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap6 (165+t.val) = true := by decide +kernel
theorem projection6valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap6 (181+t.val) = true := by decide +kernel
end Smale7.C07

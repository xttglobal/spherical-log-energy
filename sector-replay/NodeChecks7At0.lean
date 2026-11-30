/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots7
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection7valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (69+t.val) = true := by decide +kernel
theorem projection7valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (85+t.val) = true := by decide +kernel
theorem projection7valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (101+t.val) = true := by decide +kernel
theorem projection7valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (117+t.val) = true := by decide +kernel
theorem projection7valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (133+t.val) = true := by decide +kernel
theorem projection7valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (149+t.val) = true := by decide +kernel
theorem projection7valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (165+t.val) = true := by decide +kernel
theorem projection7valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (181+t.val) = true := by decide +kernel
end Smale7.C07

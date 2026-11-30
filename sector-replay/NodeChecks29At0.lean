/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots29
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection29valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap29 (69+t.val) = true := by decide +kernel
theorem projection29valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap29 (85+t.val) = true := by decide +kernel
theorem projection29valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap29 (101+t.val) = true := by decide +kernel
theorem projection29valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap29 (117+t.val) = true := by decide +kernel
theorem projection29valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap29 (133+t.val) = true := by decide +kernel
theorem projection29valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap29 (149+t.val) = true := by decide +kernel
theorem projection29valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap29 (165+t.val) = true := by decide +kernel
theorem projection29valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap29 (181+t.val) = true := by decide +kernel
end Smale7.C07

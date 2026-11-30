/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots62
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection62valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap62 (69+t.val) = true := by decide +kernel
theorem projection62valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap62 (85+t.val) = true := by decide +kernel
theorem projection62valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap62 (101+t.val) = true := by decide +kernel
theorem projection62valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap62 (117+t.val) = true := by decide +kernel
theorem projection62valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap62 (133+t.val) = true := by decide +kernel
theorem projection62valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap62 (149+t.val) = true := by decide +kernel
theorem projection62valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap62 (165+t.val) = true := by decide +kernel
theorem projection62valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap62 (181+t.val) = true := by decide +kernel
end Smale7.C07

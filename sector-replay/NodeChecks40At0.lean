/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots40
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection40valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (69+t.val) = true := by decide +kernel
theorem projection40valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (85+t.val) = true := by decide +kernel
theorem projection40valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (101+t.val) = true := by decide +kernel
theorem projection40valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (117+t.val) = true := by decide +kernel
theorem projection40valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (133+t.val) = true := by decide +kernel
theorem projection40valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (149+t.val) = true := by decide +kernel
theorem projection40valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (165+t.val) = true := by decide +kernel
theorem projection40valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (181+t.val) = true := by decide +kernel
end Smale7.C07

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots32
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection32valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (69+t.val) = true := by decide +kernel
theorem projection32valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (85+t.val) = true := by decide +kernel
theorem projection32valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (101+t.val) = true := by decide +kernel
theorem projection32valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (117+t.val) = true := by decide +kernel
theorem projection32valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (133+t.val) = true := by decide +kernel
theorem projection32valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (149+t.val) = true := by decide +kernel
theorem projection32valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (165+t.val) = true := by decide +kernel
theorem projection32valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (181+t.val) = true := by decide +kernel
end Smale7.C07

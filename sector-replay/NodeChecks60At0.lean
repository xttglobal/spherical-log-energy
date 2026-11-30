/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots60
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection60valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (69+t.val) = true := by decide +kernel
theorem projection60valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (85+t.val) = true := by decide +kernel
theorem projection60valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (101+t.val) = true := by decide +kernel
theorem projection60valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (117+t.val) = true := by decide +kernel
theorem projection60valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (133+t.val) = true := by decide +kernel
theorem projection60valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (149+t.val) = true := by decide +kernel
theorem projection60valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (165+t.val) = true := by decide +kernel
theorem projection60valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (181+t.val) = true := by decide +kernel
end Smale7.C07

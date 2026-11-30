/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots27
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection27valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap27 (69+t.val) = true := by decide +kernel
theorem projection27valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap27 (85+t.val) = true := by decide +kernel
theorem projection27valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap27 (101+t.val) = true := by decide +kernel
theorem projection27valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap27 (117+t.val) = true := by decide +kernel
theorem projection27valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap27 (133+t.val) = true := by decide +kernel
theorem projection27valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap27 (149+t.val) = true := by decide +kernel
theorem projection27valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap27 (165+t.val) = true := by decide +kernel
theorem projection27valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap27 (181+t.val) = true := by decide +kernel
end Smale7.C07

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots59
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection59valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap59 (69+t.val) = true := by decide +kernel
theorem projection59valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap59 (85+t.val) = true := by decide +kernel
theorem projection59valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap59 (101+t.val) = true := by decide +kernel
theorem projection59valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap59 (117+t.val) = true := by decide +kernel
theorem projection59valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap59 (133+t.val) = true := by decide +kernel
theorem projection59valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap59 (149+t.val) = true := by decide +kernel
theorem projection59valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap59 (165+t.val) = true := by decide +kernel
theorem projection59valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap59 (181+t.val) = true := by decide +kernel
end Smale7.C07

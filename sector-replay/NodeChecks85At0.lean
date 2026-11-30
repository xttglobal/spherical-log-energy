/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots85
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection85valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (69+t.val) = true := by decide +kernel
theorem projection85valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (85+t.val) = true := by decide +kernel
theorem projection85valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (101+t.val) = true := by decide +kernel
theorem projection85valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (117+t.val) = true := by decide +kernel
theorem projection85valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (133+t.val) = true := by decide +kernel
theorem projection85valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (149+t.val) = true := by decide +kernel
theorem projection85valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (165+t.val) = true := by decide +kernel
theorem projection85valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (181+t.val) = true := by decide +kernel
end Smale7.C07

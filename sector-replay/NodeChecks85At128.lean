/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots85
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection85valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (197+t.val) = true := by decide +kernel
theorem projection85valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (213+t.val) = true := by decide +kernel
theorem projection85valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (229+t.val) = true := by decide +kernel
theorem projection85valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (245+t.val) = true := by decide +kernel
theorem projection85valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (261+t.val) = true := by decide +kernel
theorem projection85valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (277+t.val) = true := by decide +kernel
theorem projection85valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (293+t.val) = true := by decide +kernel
theorem projection85valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (309+t.val) = true := by decide +kernel
end Smale7.C07

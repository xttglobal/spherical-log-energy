/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots0
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection0valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap0 (197+t.val) = true := by decide +kernel
theorem projection0valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap0 (213+t.val) = true := by decide +kernel
theorem projection0valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap0 (229+t.val) = true := by decide +kernel
theorem projection0valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap0 (245+t.val) = true := by decide +kernel
theorem projection0valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap0 (261+t.val) = true := by decide +kernel
theorem projection0valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap0 (277+t.val) = true := by decide +kernel
theorem projection0valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap0 (293+t.val) = true := by decide +kernel
theorem projection0valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap0 (309+t.val) = true := by decide +kernel
end Smale7.C07

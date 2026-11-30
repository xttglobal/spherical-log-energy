/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots12
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection12valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (197+t.val) = true := by decide +kernel
theorem projection12valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (213+t.val) = true := by decide +kernel
theorem projection12valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (229+t.val) = true := by decide +kernel
theorem projection12valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (245+t.val) = true := by decide +kernel
theorem projection12valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (261+t.val) = true := by decide +kernel
theorem projection12valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (277+t.val) = true := by decide +kernel
theorem projection12valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (293+t.val) = true := by decide +kernel
theorem projection12valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (309+t.val) = true := by decide +kernel
end Smale7.C07

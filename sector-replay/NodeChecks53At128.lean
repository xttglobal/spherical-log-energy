/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots53
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection53valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap53 (197+t.val) = true := by decide +kernel
theorem projection53valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap53 (213+t.val) = true := by decide +kernel
theorem projection53valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap53 (229+t.val) = true := by decide +kernel
theorem projection53valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap53 (245+t.val) = true := by decide +kernel
theorem projection53valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap53 (261+t.val) = true := by decide +kernel
theorem projection53valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap53 (277+t.val) = true := by decide +kernel
theorem projection53valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap53 (293+t.val) = true := by decide +kernel
theorem projection53valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap53 (309+t.val) = true := by decide +kernel
end Smale7.C07

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots14
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection14valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap14 (197+t.val) = true := by decide +kernel
theorem projection14valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap14 (213+t.val) = true := by decide +kernel
theorem projection14valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap14 (229+t.val) = true := by decide +kernel
theorem projection14valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap14 (245+t.val) = true := by decide +kernel
theorem projection14valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap14 (261+t.val) = true := by decide +kernel
theorem projection14valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap14 (277+t.val) = true := by decide +kernel
theorem projection14valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap14 (293+t.val) = true := by decide +kernel
theorem projection14valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap14 (309+t.val) = true := by decide +kernel
end Smale7.C07

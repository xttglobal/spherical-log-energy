/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots2
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection2valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (197+t.val) = true := by decide +kernel
theorem projection2valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (213+t.val) = true := by decide +kernel
theorem projection2valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (229+t.val) = true := by decide +kernel
theorem projection2valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (245+t.val) = true := by decide +kernel
theorem projection2valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (261+t.val) = true := by decide +kernel
theorem projection2valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (277+t.val) = true := by decide +kernel
theorem projection2valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (293+t.val) = true := by decide +kernel
theorem projection2valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (309+t.val) = true := by decide +kernel
end Smale7.C07

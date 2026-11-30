/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots1
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection1valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (197+t.val) = true := by decide +kernel
theorem projection1valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (213+t.val) = true := by decide +kernel
theorem projection1valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (229+t.val) = true := by decide +kernel
theorem projection1valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (245+t.val) = true := by decide +kernel
theorem projection1valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (261+t.val) = true := by decide +kernel
theorem projection1valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (277+t.val) = true := by decide +kernel
theorem projection1valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (293+t.val) = true := by decide +kernel
theorem projection1valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (309+t.val) = true := by decide +kernel
end Smale7.C07

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots15
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection15valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (197+t.val) = true := by decide +kernel
theorem projection15valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (213+t.val) = true := by decide +kernel
theorem projection15valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (229+t.val) = true := by decide +kernel
theorem projection15valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (245+t.val) = true := by decide +kernel
theorem projection15valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (261+t.val) = true := by decide +kernel
theorem projection15valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (277+t.val) = true := by decide +kernel
theorem projection15valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (293+t.val) = true := by decide +kernel
theorem projection15valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (309+t.val) = true := by decide +kernel
end Smale7.C07

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots41
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection41valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap41 (197+t.val) = true := by decide +kernel
theorem projection41valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap41 (213+t.val) = true := by decide +kernel
theorem projection41valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap41 (229+t.val) = true := by decide +kernel
theorem projection41valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap41 (245+t.val) = true := by decide +kernel
theorem projection41valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap41 (261+t.val) = true := by decide +kernel
theorem projection41valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap41 (277+t.val) = true := by decide +kernel
theorem projection41valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap41 (293+t.val) = true := by decide +kernel
theorem projection41valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap41 (309+t.val) = true := by decide +kernel
end Smale7.C07

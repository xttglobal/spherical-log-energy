/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots83
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection83valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (197+t.val) = true := by decide +kernel
theorem projection83valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (213+t.val) = true := by decide +kernel
theorem projection83valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (229+t.val) = true := by decide +kernel
theorem projection83valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (245+t.val) = true := by decide +kernel
theorem projection83valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (261+t.val) = true := by decide +kernel
theorem projection83valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (277+t.val) = true := by decide +kernel
theorem projection83valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (293+t.val) = true := by decide +kernel
theorem projection83valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (309+t.val) = true := by decide +kernel
end Smale7.C07

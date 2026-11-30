/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots46
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection46valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap46 (197+t.val) = true := by decide +kernel
theorem projection46valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap46 (213+t.val) = true := by decide +kernel
theorem projection46valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap46 (229+t.val) = true := by decide +kernel
theorem projection46valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap46 (245+t.val) = true := by decide +kernel
theorem projection46valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap46 (261+t.val) = true := by decide +kernel
theorem projection46valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap46 (277+t.val) = true := by decide +kernel
theorem projection46valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap46 (293+t.val) = true := by decide +kernel
theorem projection46valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap46 (309+t.val) = true := by decide +kernel
end Smale7.C07

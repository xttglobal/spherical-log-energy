/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots39
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection39valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap39 (197+t.val) = true := by decide +kernel
theorem projection39valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap39 (213+t.val) = true := by decide +kernel
theorem projection39valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap39 (229+t.val) = true := by decide +kernel
theorem projection39valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap39 (245+t.val) = true := by decide +kernel
theorem projection39valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap39 (261+t.val) = true := by decide +kernel
theorem projection39valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap39 (277+t.val) = true := by decide +kernel
theorem projection39valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap39 (293+t.val) = true := by decide +kernel
theorem projection39valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap39 (309+t.val) = true := by decide +kernel
end Smale7.C07

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots52
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection52valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap52 (197+t.val) = true := by decide +kernel
theorem projection52valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap52 (213+t.val) = true := by decide +kernel
theorem projection52valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap52 (229+t.val) = true := by decide +kernel
theorem projection52valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap52 (245+t.val) = true := by decide +kernel
theorem projection52valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap52 (261+t.val) = true := by decide +kernel
theorem projection52valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap52 (277+t.val) = true := by decide +kernel
theorem projection52valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap52 (293+t.val) = true := by decide +kernel
theorem projection52valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap52 (309+t.val) = true := by decide +kernel
end Smale7.C07

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots26
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection26valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap26 (197+t.val) = true := by decide +kernel
theorem projection26valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap26 (213+t.val) = true := by decide +kernel
theorem projection26valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap26 (229+t.val) = true := by decide +kernel
theorem projection26valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap26 (245+t.val) = true := by decide +kernel
theorem projection26valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap26 (261+t.val) = true := by decide +kernel
theorem projection26valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap26 (277+t.val) = true := by decide +kernel
theorem projection26valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap26 (293+t.val) = true := by decide +kernel
theorem projection26valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap26 (309+t.val) = true := by decide +kernel
end Smale7.C07

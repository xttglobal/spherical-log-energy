/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots24
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection24valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (197+t.val) = true := by decide +kernel
theorem projection24valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (213+t.val) = true := by decide +kernel
theorem projection24valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (229+t.val) = true := by decide +kernel
theorem projection24valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (245+t.val) = true := by decide +kernel
theorem projection24valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (261+t.val) = true := by decide +kernel
theorem projection24valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (277+t.val) = true := by decide +kernel
theorem projection24valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (293+t.val) = true := by decide +kernel
theorem projection24valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (309+t.val) = true := by decide +kernel
end Smale7.C07

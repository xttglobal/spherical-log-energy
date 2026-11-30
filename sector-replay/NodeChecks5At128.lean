/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots5
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection5valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap5 (197+t.val) = true := by decide +kernel
theorem projection5valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap5 (213+t.val) = true := by decide +kernel
theorem projection5valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap5 (229+t.val) = true := by decide +kernel
theorem projection5valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap5 (245+t.val) = true := by decide +kernel
theorem projection5valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap5 (261+t.val) = true := by decide +kernel
theorem projection5valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap5 (277+t.val) = true := by decide +kernel
theorem projection5valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap5 (293+t.val) = true := by decide +kernel
theorem projection5valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap5 (309+t.val) = true := by decide +kernel
end Smale7.C07

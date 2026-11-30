/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots50
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection50valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (197+t.val) = true := by decide +kernel
theorem projection50valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (213+t.val) = true := by decide +kernel
theorem projection50valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (229+t.val) = true := by decide +kernel
theorem projection50valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (245+t.val) = true := by decide +kernel
theorem projection50valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (261+t.val) = true := by decide +kernel
theorem projection50valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (277+t.val) = true := by decide +kernel
theorem projection50valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (293+t.val) = true := by decide +kernel
theorem projection50valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (309+t.val) = true := by decide +kernel
end Smale7.C07

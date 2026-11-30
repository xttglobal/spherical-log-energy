/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots71
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection71valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap71 (197+t.val) = true := by decide +kernel
theorem projection71valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap71 (213+t.val) = true := by decide +kernel
theorem projection71valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap71 (229+t.val) = true := by decide +kernel
theorem projection71valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap71 (245+t.val) = true := by decide +kernel
theorem projection71valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap71 (261+t.val) = true := by decide +kernel
theorem projection71valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap71 (277+t.val) = true := by decide +kernel
theorem projection71valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap71 (293+t.val) = true := by decide +kernel
theorem projection71valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap71 (309+t.val) = true := by decide +kernel
end Smale7.C07

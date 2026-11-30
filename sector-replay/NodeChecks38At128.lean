/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots38
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection38valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap38 (197+t.val) = true := by decide +kernel
theorem projection38valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap38 (213+t.val) = true := by decide +kernel
theorem projection38valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap38 (229+t.val) = true := by decide +kernel
theorem projection38valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap38 (245+t.val) = true := by decide +kernel
theorem projection38valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap38 (261+t.val) = true := by decide +kernel
theorem projection38valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap38 (277+t.val) = true := by decide +kernel
theorem projection38valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap38 (293+t.val) = true := by decide +kernel
theorem projection38valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap38 (309+t.val) = true := by decide +kernel
end Smale7.C07

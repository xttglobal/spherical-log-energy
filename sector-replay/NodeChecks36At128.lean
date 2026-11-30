/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots36
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection36valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap36 (197+t.val) = true := by decide +kernel
theorem projection36valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap36 (213+t.val) = true := by decide +kernel
theorem projection36valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap36 (229+t.val) = true := by decide +kernel
theorem projection36valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap36 (245+t.val) = true := by decide +kernel
theorem projection36valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap36 (261+t.val) = true := by decide +kernel
theorem projection36valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap36 (277+t.val) = true := by decide +kernel
theorem projection36valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap36 (293+t.val) = true := by decide +kernel
theorem projection36valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap36 (309+t.val) = true := by decide +kernel
end Smale7.C07

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots94
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection94valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (197+t.val) = true := by decide +kernel
theorem projection94valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (213+t.val) = true := by decide +kernel
theorem projection94valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (229+t.val) = true := by decide +kernel
theorem projection94valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (245+t.val) = true := by decide +kernel
theorem projection94valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (261+t.val) = true := by decide +kernel
theorem projection94valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (277+t.val) = true := by decide +kernel
theorem projection94valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (293+t.val) = true := by decide +kernel
theorem projection94valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (309+t.val) = true := by decide +kernel
end Smale7.C07

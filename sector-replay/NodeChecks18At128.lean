/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots18
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection18valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap18 (197+t.val) = true := by decide +kernel
theorem projection18valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap18 (213+t.val) = true := by decide +kernel
theorem projection18valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap18 (229+t.val) = true := by decide +kernel
theorem projection18valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap18 (245+t.val) = true := by decide +kernel
theorem projection18valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap18 (261+t.val) = true := by decide +kernel
theorem projection18valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap18 (277+t.val) = true := by decide +kernel
theorem projection18valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap18 (293+t.val) = true := by decide +kernel
theorem projection18valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap18 (309+t.val) = true := by decide +kernel
end Smale7.C07

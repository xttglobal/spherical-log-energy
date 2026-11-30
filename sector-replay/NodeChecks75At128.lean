/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots75
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection75valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (197+t.val) = true := by decide +kernel
theorem projection75valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (213+t.val) = true := by decide +kernel
theorem projection75valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (229+t.val) = true := by decide +kernel
theorem projection75valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (245+t.val) = true := by decide +kernel
theorem projection75valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (261+t.val) = true := by decide +kernel
theorem projection75valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (277+t.val) = true := by decide +kernel
theorem projection75valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (293+t.val) = true := by decide +kernel
theorem projection75valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (309+t.val) = true := by decide +kernel
end Smale7.C07

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots74
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection74valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap74 (197+t.val) = true := by decide +kernel
theorem projection74valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap74 (213+t.val) = true := by decide +kernel
theorem projection74valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap74 (229+t.val) = true := by decide +kernel
theorem projection74valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap74 (245+t.val) = true := by decide +kernel
theorem projection74valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap74 (261+t.val) = true := by decide +kernel
theorem projection74valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap74 (277+t.val) = true := by decide +kernel
theorem projection74valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap74 (293+t.val) = true := by decide +kernel
theorem projection74valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap74 (309+t.val) = true := by decide +kernel
end Smale7.C07

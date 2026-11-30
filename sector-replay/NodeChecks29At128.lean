/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots29
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection29valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap29 (197+t.val) = true := by decide +kernel
theorem projection29valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap29 (213+t.val) = true := by decide +kernel
theorem projection29valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap29 (229+t.val) = true := by decide +kernel
theorem projection29valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap29 (245+t.val) = true := by decide +kernel
theorem projection29valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap29 (261+t.val) = true := by decide +kernel
theorem projection29valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap29 (277+t.val) = true := by decide +kernel
theorem projection29valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap29 (293+t.val) = true := by decide +kernel
theorem projection29valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap29 (309+t.val) = true := by decide +kernel
end Smale7.C07

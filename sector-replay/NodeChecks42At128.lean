/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots42
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection42valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (197+t.val) = true := by decide +kernel
theorem projection42valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (213+t.val) = true := by decide +kernel
theorem projection42valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (229+t.val) = true := by decide +kernel
theorem projection42valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (245+t.val) = true := by decide +kernel
theorem projection42valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (261+t.val) = true := by decide +kernel
theorem projection42valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (277+t.val) = true := by decide +kernel
theorem projection42valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (293+t.val) = true := by decide +kernel
theorem projection42valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (309+t.val) = true := by decide +kernel
end Smale7.C07

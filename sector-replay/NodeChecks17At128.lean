/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots17
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection17valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap17 (197+t.val) = true := by decide +kernel
theorem projection17valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap17 (213+t.val) = true := by decide +kernel
theorem projection17valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap17 (229+t.val) = true := by decide +kernel
theorem projection17valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap17 (245+t.val) = true := by decide +kernel
theorem projection17valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap17 (261+t.val) = true := by decide +kernel
theorem projection17valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap17 (277+t.val) = true := by decide +kernel
theorem projection17valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap17 (293+t.val) = true := by decide +kernel
theorem projection17valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap17 (309+t.val) = true := by decide +kernel
end Smale7.C07

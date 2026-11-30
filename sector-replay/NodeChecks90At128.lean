/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots90
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection90valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (197+t.val) = true := by decide +kernel
theorem projection90valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (213+t.val) = true := by decide +kernel
theorem projection90valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (229+t.val) = true := by decide +kernel
theorem projection90valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (245+t.val) = true := by decide +kernel
theorem projection90valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (261+t.val) = true := by decide +kernel
theorem projection90valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (277+t.val) = true := by decide +kernel
theorem projection90valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (293+t.val) = true := by decide +kernel
theorem projection90valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (309+t.val) = true := by decide +kernel
end Smale7.C07

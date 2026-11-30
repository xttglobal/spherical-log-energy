/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots43
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection43valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap43 (197+t.val) = true := by decide +kernel
theorem projection43valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap43 (213+t.val) = true := by decide +kernel
theorem projection43valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap43 (229+t.val) = true := by decide +kernel
theorem projection43valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap43 (245+t.val) = true := by decide +kernel
theorem projection43valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap43 (261+t.val) = true := by decide +kernel
theorem projection43valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap43 (277+t.val) = true := by decide +kernel
theorem projection43valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap43 (293+t.val) = true := by decide +kernel
theorem projection43valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap43 (309+t.val) = true := by decide +kernel
end Smale7.C07

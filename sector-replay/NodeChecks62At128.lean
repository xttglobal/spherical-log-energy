/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots62
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection62valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap62 (197+t.val) = true := by decide +kernel
theorem projection62valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap62 (213+t.val) = true := by decide +kernel
theorem projection62valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap62 (229+t.val) = true := by decide +kernel
theorem projection62valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap62 (245+t.val) = true := by decide +kernel
theorem projection62valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap62 (261+t.val) = true := by decide +kernel
theorem projection62valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap62 (277+t.val) = true := by decide +kernel
theorem projection62valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap62 (293+t.val) = true := by decide +kernel
theorem projection62valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap62 (309+t.val) = true := by decide +kernel
end Smale7.C07

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots40
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection40valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (197+t.val) = true := by decide +kernel
theorem projection40valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (213+t.val) = true := by decide +kernel
theorem projection40valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (229+t.val) = true := by decide +kernel
theorem projection40valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (245+t.val) = true := by decide +kernel
theorem projection40valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (261+t.val) = true := by decide +kernel
theorem projection40valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (277+t.val) = true := by decide +kernel
theorem projection40valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (293+t.val) = true := by decide +kernel
theorem projection40valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (309+t.val) = true := by decide +kernel
end Smale7.C07

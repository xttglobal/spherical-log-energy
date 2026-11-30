/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots61
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection61valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (197+t.val) = true := by decide +kernel
theorem projection61valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (213+t.val) = true := by decide +kernel
theorem projection61valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (229+t.val) = true := by decide +kernel
theorem projection61valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (245+t.val) = true := by decide +kernel
theorem projection61valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (261+t.val) = true := by decide +kernel
theorem projection61valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (277+t.val) = true := by decide +kernel
theorem projection61valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (293+t.val) = true := by decide +kernel
theorem projection61valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (309+t.val) = true := by decide +kernel
end Smale7.C07

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots7
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection7valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (197+t.val) = true := by decide +kernel
theorem projection7valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (213+t.val) = true := by decide +kernel
theorem projection7valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (229+t.val) = true := by decide +kernel
theorem projection7valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (245+t.val) = true := by decide +kernel
theorem projection7valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (261+t.val) = true := by decide +kernel
theorem projection7valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (277+t.val) = true := by decide +kernel
theorem projection7valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (293+t.val) = true := by decide +kernel
theorem projection7valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (309+t.val) = true := by decide +kernel
end Smale7.C07

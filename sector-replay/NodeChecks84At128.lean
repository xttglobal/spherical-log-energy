/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots84
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection84valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (197+t.val) = true := by decide +kernel
theorem projection84valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (213+t.val) = true := by decide +kernel
theorem projection84valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (229+t.val) = true := by decide +kernel
theorem projection84valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (245+t.val) = true := by decide +kernel
theorem projection84valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (261+t.val) = true := by decide +kernel
theorem projection84valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (277+t.val) = true := by decide +kernel
theorem projection84valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (293+t.val) = true := by decide +kernel
theorem projection84valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (309+t.val) = true := by decide +kernel
end Smale7.C07

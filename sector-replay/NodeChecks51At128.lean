/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots51
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection51valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap51 (197+t.val) = true := by decide +kernel
theorem projection51valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap51 (213+t.val) = true := by decide +kernel
theorem projection51valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap51 (229+t.val) = true := by decide +kernel
theorem projection51valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap51 (245+t.val) = true := by decide +kernel
theorem projection51valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap51 (261+t.val) = true := by decide +kernel
theorem projection51valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap51 (277+t.val) = true := by decide +kernel
theorem projection51valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap51 (293+t.val) = true := by decide +kernel
theorem projection51valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap51 (309+t.val) = true := by decide +kernel
end Smale7.C07

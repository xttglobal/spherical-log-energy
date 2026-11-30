/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots20
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection20valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap20 (197+t.val) = true := by decide +kernel
theorem projection20valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap20 (213+t.val) = true := by decide +kernel
theorem projection20valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap20 (229+t.val) = true := by decide +kernel
theorem projection20valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap20 (245+t.val) = true := by decide +kernel
theorem projection20valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap20 (261+t.val) = true := by decide +kernel
theorem projection20valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap20 (277+t.val) = true := by decide +kernel
theorem projection20valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap20 (293+t.val) = true := by decide +kernel
theorem projection20valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap20 (309+t.val) = true := by decide +kernel
end Smale7.C07

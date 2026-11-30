/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots48
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection48valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (197+t.val) = true := by decide +kernel
theorem projection48valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (213+t.val) = true := by decide +kernel
theorem projection48valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (229+t.val) = true := by decide +kernel
theorem projection48valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (245+t.val) = true := by decide +kernel
theorem projection48valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (261+t.val) = true := by decide +kernel
theorem projection48valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (277+t.val) = true := by decide +kernel
theorem projection48valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (293+t.val) = true := by decide +kernel
theorem projection48valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (309+t.val) = true := by decide +kernel
end Smale7.C07

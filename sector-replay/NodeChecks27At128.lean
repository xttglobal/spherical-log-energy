/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots27
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection27valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap27 (197+t.val) = true := by decide +kernel
theorem projection27valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap27 (213+t.val) = true := by decide +kernel
theorem projection27valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap27 (229+t.val) = true := by decide +kernel
theorem projection27valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap27 (245+t.val) = true := by decide +kernel
theorem projection27valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap27 (261+t.val) = true := by decide +kernel
theorem projection27valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap27 (277+t.val) = true := by decide +kernel
theorem projection27valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap27 (293+t.val) = true := by decide +kernel
theorem projection27valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap27 (309+t.val) = true := by decide +kernel
end Smale7.C07

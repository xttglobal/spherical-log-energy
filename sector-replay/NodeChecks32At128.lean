/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots32
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection32valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (197+t.val) = true := by decide +kernel
theorem projection32valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (213+t.val) = true := by decide +kernel
theorem projection32valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (229+t.val) = true := by decide +kernel
theorem projection32valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (245+t.val) = true := by decide +kernel
theorem projection32valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (261+t.val) = true := by decide +kernel
theorem projection32valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (277+t.val) = true := by decide +kernel
theorem projection32valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (293+t.val) = true := by decide +kernel
theorem projection32valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (309+t.val) = true := by decide +kernel
end Smale7.C07

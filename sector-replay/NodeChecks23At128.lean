/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots23
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection23valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap23 (197+t.val) = true := by decide +kernel
theorem projection23valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap23 (213+t.val) = true := by decide +kernel
theorem projection23valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap23 (229+t.val) = true := by decide +kernel
theorem projection23valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap23 (245+t.val) = true := by decide +kernel
theorem projection23valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap23 (261+t.val) = true := by decide +kernel
theorem projection23valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap23 (277+t.val) = true := by decide +kernel
theorem projection23valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap23 (293+t.val) = true := by decide +kernel
theorem projection23valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap23 (309+t.val) = true := by decide +kernel
end Smale7.C07

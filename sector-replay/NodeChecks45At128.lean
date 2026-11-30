/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots45
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection45valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap45 (197+t.val) = true := by decide +kernel
theorem projection45valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap45 (213+t.val) = true := by decide +kernel
theorem projection45valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap45 (229+t.val) = true := by decide +kernel
theorem projection45valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap45 (245+t.val) = true := by decide +kernel
theorem projection45valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap45 (261+t.val) = true := by decide +kernel
theorem projection45valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap45 (277+t.val) = true := by decide +kernel
theorem projection45valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap45 (293+t.val) = true := by decide +kernel
theorem projection45valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap45 (309+t.val) = true := by decide +kernel
end Smale7.C07

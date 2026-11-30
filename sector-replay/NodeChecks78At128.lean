/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots78
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection78valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap78 (197+t.val) = true := by decide +kernel
theorem projection78valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap78 (213+t.val) = true := by decide +kernel
theorem projection78valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap78 (229+t.val) = true := by decide +kernel
theorem projection78valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap78 (245+t.val) = true := by decide +kernel
theorem projection78valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap78 (261+t.val) = true := by decide +kernel
theorem projection78valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap78 (277+t.val) = true := by decide +kernel
theorem projection78valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap78 (293+t.val) = true := by decide +kernel
theorem projection78valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap78 (309+t.val) = true := by decide +kernel
end Smale7.C07

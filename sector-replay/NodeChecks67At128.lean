/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots67
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection67valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap67 (197+t.val) = true := by decide +kernel
theorem projection67valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap67 (213+t.val) = true := by decide +kernel
theorem projection67valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap67 (229+t.val) = true := by decide +kernel
theorem projection67valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap67 (245+t.val) = true := by decide +kernel
theorem projection67valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap67 (261+t.val) = true := by decide +kernel
theorem projection67valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap67 (277+t.val) = true := by decide +kernel
theorem projection67valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap67 (293+t.val) = true := by decide +kernel
theorem projection67valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap67 (309+t.val) = true := by decide +kernel
end Smale7.C07

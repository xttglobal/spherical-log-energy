/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots28
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection28valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap28 (197+t.val) = true := by decide +kernel
theorem projection28valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap28 (213+t.val) = true := by decide +kernel
theorem projection28valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap28 (229+t.val) = true := by decide +kernel
theorem projection28valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap28 (245+t.val) = true := by decide +kernel
theorem projection28valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap28 (261+t.val) = true := by decide +kernel
theorem projection28valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap28 (277+t.val) = true := by decide +kernel
theorem projection28valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap28 (293+t.val) = true := by decide +kernel
theorem projection28valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap28 (309+t.val) = true := by decide +kernel
end Smale7.C07

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots33
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection33valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap33 (197+t.val) = true := by decide +kernel
theorem projection33valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap33 (213+t.val) = true := by decide +kernel
theorem projection33valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap33 (229+t.val) = true := by decide +kernel
theorem projection33valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap33 (245+t.val) = true := by decide +kernel
theorem projection33valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap33 (261+t.val) = true := by decide +kernel
theorem projection33valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap33 (277+t.val) = true := by decide +kernel
theorem projection33valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap33 (293+t.val) = true := by decide +kernel
theorem projection33valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap33 (309+t.val) = true := by decide +kernel
end Smale7.C07

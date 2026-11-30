/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots91
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection91valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap91 (197+t.val) = true := by decide +kernel
theorem projection91valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap91 (213+t.val) = true := by decide +kernel
theorem projection91valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap91 (229+t.val) = true := by decide +kernel
theorem projection91valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap91 (245+t.val) = true := by decide +kernel
theorem projection91valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap91 (261+t.val) = true := by decide +kernel
theorem projection91valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap91 (277+t.val) = true := by decide +kernel
theorem projection91valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap91 (293+t.val) = true := by decide +kernel
theorem projection91valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap91 (309+t.val) = true := by decide +kernel
end Smale7.C07

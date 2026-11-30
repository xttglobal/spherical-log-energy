/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots87
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection87valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap87 (197+t.val) = true := by decide +kernel
theorem projection87valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap87 (213+t.val) = true := by decide +kernel
theorem projection87valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap87 (229+t.val) = true := by decide +kernel
theorem projection87valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap87 (245+t.val) = true := by decide +kernel
theorem projection87valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap87 (261+t.val) = true := by decide +kernel
theorem projection87valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap87 (277+t.val) = true := by decide +kernel
theorem projection87valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap87 (293+t.val) = true := by decide +kernel
theorem projection87valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap87 (309+t.val) = true := by decide +kernel
end Smale7.C07

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots10
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection10valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (197+t.val) = true := by decide +kernel
theorem projection10valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (213+t.val) = true := by decide +kernel
theorem projection10valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (229+t.val) = true := by decide +kernel
theorem projection10valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (245+t.val) = true := by decide +kernel
theorem projection10valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (261+t.val) = true := by decide +kernel
theorem projection10valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (277+t.val) = true := by decide +kernel
theorem projection10valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (293+t.val) = true := by decide +kernel
theorem projection10valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (309+t.val) = true := by decide +kernel
end Smale7.C07

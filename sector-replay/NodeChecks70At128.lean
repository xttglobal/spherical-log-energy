/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots70
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection70valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (197+t.val) = true := by decide +kernel
theorem projection70valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (213+t.val) = true := by decide +kernel
theorem projection70valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (229+t.val) = true := by decide +kernel
theorem projection70valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (245+t.val) = true := by decide +kernel
theorem projection70valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (261+t.val) = true := by decide +kernel
theorem projection70valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (277+t.val) = true := by decide +kernel
theorem projection70valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (293+t.val) = true := by decide +kernel
theorem projection70valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (309+t.val) = true := by decide +kernel
end Smale7.C07

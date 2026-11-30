/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots6
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection6valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap6 (197+t.val) = true := by decide +kernel
theorem projection6valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap6 (213+t.val) = true := by decide +kernel
theorem projection6valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap6 (229+t.val) = true := by decide +kernel
theorem projection6valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap6 (245+t.val) = true := by decide +kernel
theorem projection6valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap6 (261+t.val) = true := by decide +kernel
theorem projection6valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap6 (277+t.val) = true := by decide +kernel
theorem projection6valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap6 (293+t.val) = true := by decide +kernel
theorem projection6valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap6 (309+t.val) = true := by decide +kernel
end Smale7.C07

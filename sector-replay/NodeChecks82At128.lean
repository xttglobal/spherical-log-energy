/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots82
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection82valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (197+t.val) = true := by decide +kernel
theorem projection82valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (213+t.val) = true := by decide +kernel
theorem projection82valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (229+t.val) = true := by decide +kernel
theorem projection82valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (245+t.val) = true := by decide +kernel
theorem projection82valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (261+t.val) = true := by decide +kernel
theorem projection82valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (277+t.val) = true := by decide +kernel
theorem projection82valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (293+t.val) = true := by decide +kernel
theorem projection82valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (309+t.val) = true := by decide +kernel
end Smale7.C07

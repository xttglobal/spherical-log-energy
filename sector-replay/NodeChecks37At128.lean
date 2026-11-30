/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots37
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection37valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap37 (197+t.val) = true := by decide +kernel
theorem projection37valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap37 (213+t.val) = true := by decide +kernel
theorem projection37valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap37 (229+t.val) = true := by decide +kernel
theorem projection37valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap37 (245+t.val) = true := by decide +kernel
theorem projection37valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap37 (261+t.val) = true := by decide +kernel
theorem projection37valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap37 (277+t.val) = true := by decide +kernel
theorem projection37valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap37 (293+t.val) = true := by decide +kernel
theorem projection37valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap37 (309+t.val) = true := by decide +kernel
end Smale7.C07

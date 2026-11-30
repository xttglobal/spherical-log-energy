/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots80
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection80valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (197+t.val) = true := by decide +kernel
theorem projection80valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (213+t.val) = true := by decide +kernel
theorem projection80valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (229+t.val) = true := by decide +kernel
theorem projection80valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (245+t.val) = true := by decide +kernel
theorem projection80valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (261+t.val) = true := by decide +kernel
theorem projection80valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (277+t.val) = true := by decide +kernel
theorem projection80valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (293+t.val) = true := by decide +kernel
theorem projection80valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (309+t.val) = true := by decide +kernel
end Smale7.C07

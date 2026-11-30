/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots11
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection11valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (197+t.val) = true := by decide +kernel
theorem projection11valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (213+t.val) = true := by decide +kernel
theorem projection11valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (229+t.val) = true := by decide +kernel
theorem projection11valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (245+t.val) = true := by decide +kernel
theorem projection11valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (261+t.val) = true := by decide +kernel
theorem projection11valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (277+t.val) = true := by decide +kernel
theorem projection11valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (293+t.val) = true := by decide +kernel
theorem projection11valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (309+t.val) = true := by decide +kernel
end Smale7.C07

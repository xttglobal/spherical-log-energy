/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots60
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection60valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (197+t.val) = true := by decide +kernel
theorem projection60valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (213+t.val) = true := by decide +kernel
theorem projection60valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (229+t.val) = true := by decide +kernel
theorem projection60valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (245+t.val) = true := by decide +kernel
theorem projection60valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (261+t.val) = true := by decide +kernel
theorem projection60valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (277+t.val) = true := by decide +kernel
theorem projection60valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (293+t.val) = true := by decide +kernel
theorem projection60valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (309+t.val) = true := by decide +kernel
end Smale7.C07

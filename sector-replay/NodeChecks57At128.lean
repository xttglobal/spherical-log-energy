/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots57
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection57valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap57 (197+t.val) = true := by decide +kernel
theorem projection57valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap57 (213+t.val) = true := by decide +kernel
theorem projection57valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap57 (229+t.val) = true := by decide +kernel
theorem projection57valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap57 (245+t.val) = true := by decide +kernel
theorem projection57valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap57 (261+t.val) = true := by decide +kernel
theorem projection57valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap57 (277+t.val) = true := by decide +kernel
theorem projection57valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap57 (293+t.val) = true := by decide +kernel
theorem projection57valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap57 (309+t.val) = true := by decide +kernel
end Smale7.C07

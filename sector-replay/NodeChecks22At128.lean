/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots22
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection22valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap22 (197+t.val) = true := by decide +kernel
theorem projection22valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap22 (213+t.val) = true := by decide +kernel
theorem projection22valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap22 (229+t.val) = true := by decide +kernel
theorem projection22valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap22 (245+t.val) = true := by decide +kernel
theorem projection22valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap22 (261+t.val) = true := by decide +kernel
theorem projection22valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap22 (277+t.val) = true := by decide +kernel
theorem projection22valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap22 (293+t.val) = true := by decide +kernel
theorem projection22valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap22 (309+t.val) = true := by decide +kernel
end Smale7.C07

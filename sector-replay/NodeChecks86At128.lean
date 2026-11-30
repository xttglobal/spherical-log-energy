/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots86
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection86valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (197+t.val) = true := by decide +kernel
theorem projection86valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (213+t.val) = true := by decide +kernel
theorem projection86valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (229+t.val) = true := by decide +kernel
theorem projection86valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (245+t.val) = true := by decide +kernel
theorem projection86valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (261+t.val) = true := by decide +kernel
theorem projection86valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (277+t.val) = true := by decide +kernel
theorem projection86valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (293+t.val) = true := by decide +kernel
theorem projection86valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (309+t.val) = true := by decide +kernel
end Smale7.C07

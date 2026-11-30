/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots34
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection34valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap34 (197+t.val) = true := by decide +kernel
theorem projection34valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap34 (213+t.val) = true := by decide +kernel
theorem projection34valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap34 (229+t.val) = true := by decide +kernel
theorem projection34valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap34 (245+t.val) = true := by decide +kernel
theorem projection34valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap34 (261+t.val) = true := by decide +kernel
theorem projection34valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap34 (277+t.val) = true := by decide +kernel
theorem projection34valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap34 (293+t.val) = true := by decide +kernel
theorem projection34valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap34 (309+t.val) = true := by decide +kernel
end Smale7.C07

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots31
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection31valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap31 (197+t.val) = true := by decide +kernel
theorem projection31valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap31 (213+t.val) = true := by decide +kernel
theorem projection31valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap31 (229+t.val) = true := by decide +kernel
theorem projection31valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap31 (245+t.val) = true := by decide +kernel
theorem projection31valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap31 (261+t.val) = true := by decide +kernel
theorem projection31valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap31 (277+t.val) = true := by decide +kernel
theorem projection31valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap31 (293+t.val) = true := by decide +kernel
theorem projection31valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap31 (309+t.val) = true := by decide +kernel
end Smale7.C07

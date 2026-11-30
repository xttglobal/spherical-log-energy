/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots58
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection58valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap58 (197+t.val) = true := by decide +kernel
theorem projection58valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap58 (213+t.val) = true := by decide +kernel
theorem projection58valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap58 (229+t.val) = true := by decide +kernel
theorem projection58valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap58 (245+t.val) = true := by decide +kernel
theorem projection58valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap58 (261+t.val) = true := by decide +kernel
theorem projection58valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap58 (277+t.val) = true := by decide +kernel
theorem projection58valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap58 (293+t.val) = true := by decide +kernel
theorem projection58valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap58 (309+t.val) = true := by decide +kernel
end Smale7.C07

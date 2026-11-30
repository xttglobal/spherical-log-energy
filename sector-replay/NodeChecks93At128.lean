/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots93
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection93valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (197+t.val) = true := by decide +kernel
theorem projection93valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (213+t.val) = true := by decide +kernel
theorem projection93valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (229+t.val) = true := by decide +kernel
theorem projection93valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (245+t.val) = true := by decide +kernel
theorem projection93valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (261+t.val) = true := by decide +kernel
theorem projection93valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (277+t.val) = true := by decide +kernel
theorem projection93valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (293+t.val) = true := by decide +kernel
theorem projection93valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (309+t.val) = true := by decide +kernel
end Smale7.C07

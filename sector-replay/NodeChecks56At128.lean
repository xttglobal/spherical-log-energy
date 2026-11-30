/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots56
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection56valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap56 (197+t.val) = true := by decide +kernel
theorem projection56valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap56 (213+t.val) = true := by decide +kernel
theorem projection56valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap56 (229+t.val) = true := by decide +kernel
theorem projection56valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap56 (245+t.val) = true := by decide +kernel
theorem projection56valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap56 (261+t.val) = true := by decide +kernel
theorem projection56valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap56 (277+t.val) = true := by decide +kernel
theorem projection56valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap56 (293+t.val) = true := by decide +kernel
theorem projection56valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap56 (309+t.val) = true := by decide +kernel
end Smale7.C07

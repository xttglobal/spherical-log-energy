/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots59
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection59valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap59 (197+t.val) = true := by decide +kernel
theorem projection59valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap59 (213+t.val) = true := by decide +kernel
theorem projection59valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap59 (229+t.val) = true := by decide +kernel
theorem projection59valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap59 (245+t.val) = true := by decide +kernel
theorem projection59valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap59 (261+t.val) = true := by decide +kernel
theorem projection59valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap59 (277+t.val) = true := by decide +kernel
theorem projection59valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap59 (293+t.val) = true := by decide +kernel
theorem projection59valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap59 (309+t.val) = true := by decide +kernel
end Smale7.C07

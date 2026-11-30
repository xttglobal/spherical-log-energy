/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots4
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection4valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap4 (197+t.val) = true := by decide +kernel
theorem projection4valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap4 (213+t.val) = true := by decide +kernel
theorem projection4valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap4 (229+t.val) = true := by decide +kernel
theorem projection4valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap4 (245+t.val) = true := by decide +kernel
theorem projection4valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap4 (261+t.val) = true := by decide +kernel
theorem projection4valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap4 (277+t.val) = true := by decide +kernel
theorem projection4valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap4 (293+t.val) = true := by decide +kernel
theorem projection4valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap4 (309+t.val) = true := by decide +kernel
end Smale7.C07

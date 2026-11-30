/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots4
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection4valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap4 (69+t.val) = true := by decide +kernel
theorem projection4valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap4 (85+t.val) = true := by decide +kernel
theorem projection4valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap4 (101+t.val) = true := by decide +kernel
theorem projection4valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap4 (117+t.val) = true := by decide +kernel
theorem projection4valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap4 (133+t.val) = true := by decide +kernel
theorem projection4valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap4 (149+t.val) = true := by decide +kernel
theorem projection4valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap4 (165+t.val) = true := by decide +kernel
theorem projection4valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap4 (181+t.val) = true := by decide +kernel
end Smale7.C07

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots45
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection45valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap45 (69+t.val) = true := by decide +kernel
theorem projection45valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap45 (85+t.val) = true := by decide +kernel
theorem projection45valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap45 (101+t.val) = true := by decide +kernel
theorem projection45valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap45 (117+t.val) = true := by decide +kernel
theorem projection45valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap45 (133+t.val) = true := by decide +kernel
theorem projection45valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap45 (149+t.val) = true := by decide +kernel
theorem projection45valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap45 (165+t.val) = true := by decide +kernel
theorem projection45valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap45 (181+t.val) = true := by decide +kernel
end Smale7.C07

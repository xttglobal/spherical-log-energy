/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots38
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection38valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap38 (69+t.val) = true := by decide +kernel
theorem projection38valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap38 (85+t.val) = true := by decide +kernel
theorem projection38valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap38 (101+t.val) = true := by decide +kernel
theorem projection38valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap38 (117+t.val) = true := by decide +kernel
theorem projection38valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap38 (133+t.val) = true := by decide +kernel
theorem projection38valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap38 (149+t.val) = true := by decide +kernel
theorem projection38valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap38 (165+t.val) = true := by decide +kernel
theorem projection38valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap38 (181+t.val) = true := by decide +kernel
end Smale7.C07

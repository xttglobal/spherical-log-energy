/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots25
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection25valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap25 (69+t.val) = true := by decide +kernel
theorem projection25valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap25 (85+t.val) = true := by decide +kernel
theorem projection25valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap25 (101+t.val) = true := by decide +kernel
theorem projection25valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap25 (117+t.val) = true := by decide +kernel
theorem projection25valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap25 (133+t.val) = true := by decide +kernel
theorem projection25valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap25 (149+t.val) = true := by decide +kernel
theorem projection25valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap25 (165+t.val) = true := by decide +kernel
theorem projection25valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap25 (181+t.val) = true := by decide +kernel
end Smale7.C07

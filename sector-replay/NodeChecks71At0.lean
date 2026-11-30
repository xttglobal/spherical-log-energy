/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots71
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection71valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap71 (69+t.val) = true := by decide +kernel
theorem projection71valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap71 (85+t.val) = true := by decide +kernel
theorem projection71valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap71 (101+t.val) = true := by decide +kernel
theorem projection71valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap71 (117+t.val) = true := by decide +kernel
theorem projection71valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap71 (133+t.val) = true := by decide +kernel
theorem projection71valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap71 (149+t.val) = true := by decide +kernel
theorem projection71valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap71 (165+t.val) = true := by decide +kernel
theorem projection71valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap71 (181+t.val) = true := by decide +kernel
end Smale7.C07

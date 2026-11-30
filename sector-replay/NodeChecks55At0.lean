/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots55
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection55valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap55 (69+t.val) = true := by decide +kernel
theorem projection55valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap55 (85+t.val) = true := by decide +kernel
theorem projection55valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap55 (101+t.val) = true := by decide +kernel
theorem projection55valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap55 (117+t.val) = true := by decide +kernel
theorem projection55valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap55 (133+t.val) = true := by decide +kernel
theorem projection55valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap55 (149+t.val) = true := by decide +kernel
theorem projection55valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap55 (165+t.val) = true := by decide +kernel
theorem projection55valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap55 (181+t.val) = true := by decide +kernel
end Smale7.C07

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots23
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection23valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap23 (69+t.val) = true := by decide +kernel
theorem projection23valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap23 (85+t.val) = true := by decide +kernel
theorem projection23valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap23 (101+t.val) = true := by decide +kernel
theorem projection23valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap23 (117+t.val) = true := by decide +kernel
theorem projection23valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap23 (133+t.val) = true := by decide +kernel
theorem projection23valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap23 (149+t.val) = true := by decide +kernel
theorem projection23valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap23 (165+t.val) = true := by decide +kernel
theorem projection23valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap23 (181+t.val) = true := by decide +kernel
end Smale7.C07

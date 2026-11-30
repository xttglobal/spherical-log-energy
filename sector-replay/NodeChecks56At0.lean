/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots56
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection56valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap56 (69+t.val) = true := by decide +kernel
theorem projection56valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap56 (85+t.val) = true := by decide +kernel
theorem projection56valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap56 (101+t.val) = true := by decide +kernel
theorem projection56valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap56 (117+t.val) = true := by decide +kernel
theorem projection56valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap56 (133+t.val) = true := by decide +kernel
theorem projection56valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap56 (149+t.val) = true := by decide +kernel
theorem projection56valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap56 (165+t.val) = true := by decide +kernel
theorem projection56valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap56 (181+t.val) = true := by decide +kernel
end Smale7.C07

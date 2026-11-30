/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots93
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection93valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (69+t.val) = true := by decide +kernel
theorem projection93valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (85+t.val) = true := by decide +kernel
theorem projection93valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (101+t.val) = true := by decide +kernel
theorem projection93valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (117+t.val) = true := by decide +kernel
theorem projection93valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (133+t.val) = true := by decide +kernel
theorem projection93valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (149+t.val) = true := by decide +kernel
theorem projection93valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (165+t.val) = true := by decide +kernel
theorem projection93valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (181+t.val) = true := by decide +kernel
end Smale7.C07

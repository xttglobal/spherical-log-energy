/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots34
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection34valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap34 (69+t.val) = true := by decide +kernel
theorem projection34valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap34 (85+t.val) = true := by decide +kernel
theorem projection34valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap34 (101+t.val) = true := by decide +kernel
theorem projection34valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap34 (117+t.val) = true := by decide +kernel
theorem projection34valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap34 (133+t.val) = true := by decide +kernel
theorem projection34valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap34 (149+t.val) = true := by decide +kernel
theorem projection34valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap34 (165+t.val) = true := by decide +kernel
theorem projection34valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap34 (181+t.val) = true := by decide +kernel
end Smale7.C07

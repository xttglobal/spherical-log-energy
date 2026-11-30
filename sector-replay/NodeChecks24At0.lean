/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots24
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection24valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (69+t.val) = true := by decide +kernel
theorem projection24valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (85+t.val) = true := by decide +kernel
theorem projection24valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (101+t.val) = true := by decide +kernel
theorem projection24valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (117+t.val) = true := by decide +kernel
theorem projection24valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (133+t.val) = true := by decide +kernel
theorem projection24valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (149+t.val) = true := by decide +kernel
theorem projection24valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (165+t.val) = true := by decide +kernel
theorem projection24valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (181+t.val) = true := by decide +kernel
end Smale7.C07

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots37
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection37valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap37 (69+t.val) = true := by decide +kernel
theorem projection37valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap37 (85+t.val) = true := by decide +kernel
theorem projection37valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap37 (101+t.val) = true := by decide +kernel
theorem projection37valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap37 (117+t.val) = true := by decide +kernel
theorem projection37valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap37 (133+t.val) = true := by decide +kernel
theorem projection37valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap37 (149+t.val) = true := by decide +kernel
theorem projection37valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap37 (165+t.val) = true := by decide +kernel
theorem projection37valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap37 (181+t.val) = true := by decide +kernel
end Smale7.C07

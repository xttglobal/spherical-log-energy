/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots82
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection82valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (69+t.val) = true := by decide +kernel
theorem projection82valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (85+t.val) = true := by decide +kernel
theorem projection82valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (101+t.val) = true := by decide +kernel
theorem projection82valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (117+t.val) = true := by decide +kernel
theorem projection82valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (133+t.val) = true := by decide +kernel
theorem projection82valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (149+t.val) = true := by decide +kernel
theorem projection82valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (165+t.val) = true := by decide +kernel
theorem projection82valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (181+t.val) = true := by decide +kernel
end Smale7.C07

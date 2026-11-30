/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots86
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection86valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (69+t.val) = true := by decide +kernel
theorem projection86valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (85+t.val) = true := by decide +kernel
theorem projection86valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (101+t.val) = true := by decide +kernel
theorem projection86valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (117+t.val) = true := by decide +kernel
theorem projection86valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (133+t.val) = true := by decide +kernel
theorem projection86valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (149+t.val) = true := by decide +kernel
theorem projection86valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (165+t.val) = true := by decide +kernel
theorem projection86valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (181+t.val) = true := by decide +kernel
end Smale7.C07

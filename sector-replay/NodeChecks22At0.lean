/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots22
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection22valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap22 (69+t.val) = true := by decide +kernel
theorem projection22valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap22 (85+t.val) = true := by decide +kernel
theorem projection22valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap22 (101+t.val) = true := by decide +kernel
theorem projection22valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap22 (117+t.val) = true := by decide +kernel
theorem projection22valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap22 (133+t.val) = true := by decide +kernel
theorem projection22valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap22 (149+t.val) = true := by decide +kernel
theorem projection22valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap22 (165+t.val) = true := by decide +kernel
theorem projection22valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap22 (181+t.val) = true := by decide +kernel
end Smale7.C07

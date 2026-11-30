/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots13
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection13valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (69+t.val) = true := by decide +kernel
theorem projection13valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (85+t.val) = true := by decide +kernel
theorem projection13valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (101+t.val) = true := by decide +kernel
theorem projection13valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (117+t.val) = true := by decide +kernel
theorem projection13valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (133+t.val) = true := by decide +kernel
theorem projection13valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (149+t.val) = true := by decide +kernel
theorem projection13valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (165+t.val) = true := by decide +kernel
theorem projection13valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (181+t.val) = true := by decide +kernel
end Smale7.C07

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots78
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection78valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap78 (69+t.val) = true := by decide +kernel
theorem projection78valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap78 (85+t.val) = true := by decide +kernel
theorem projection78valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap78 (101+t.val) = true := by decide +kernel
theorem projection78valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap78 (117+t.val) = true := by decide +kernel
theorem projection78valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap78 (133+t.val) = true := by decide +kernel
theorem projection78valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap78 (149+t.val) = true := by decide +kernel
theorem projection78valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap78 (165+t.val) = true := by decide +kernel
theorem projection78valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap78 (181+t.val) = true := by decide +kernel
end Smale7.C07

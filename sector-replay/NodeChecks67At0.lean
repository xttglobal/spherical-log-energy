/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots67
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection67valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap67 (69+t.val) = true := by decide +kernel
theorem projection67valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap67 (85+t.val) = true := by decide +kernel
theorem projection67valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap67 (101+t.val) = true := by decide +kernel
theorem projection67valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap67 (117+t.val) = true := by decide +kernel
theorem projection67valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap67 (133+t.val) = true := by decide +kernel
theorem projection67valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap67 (149+t.val) = true := by decide +kernel
theorem projection67valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap67 (165+t.val) = true := by decide +kernel
theorem projection67valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap67 (181+t.val) = true := by decide +kernel
end Smale7.C07

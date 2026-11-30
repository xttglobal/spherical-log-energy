/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots76
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection76valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap76 (69+t.val) = true := by decide +kernel
theorem projection76valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap76 (85+t.val) = true := by decide +kernel
theorem projection76valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap76 (101+t.val) = true := by decide +kernel
theorem projection76valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap76 (117+t.val) = true := by decide +kernel
theorem projection76valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap76 (133+t.val) = true := by decide +kernel
theorem projection76valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap76 (149+t.val) = true := by decide +kernel
theorem projection76valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap76 (165+t.val) = true := by decide +kernel
theorem projection76valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap76 (181+t.val) = true := by decide +kernel
end Smale7.C07

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots19
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection19valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (69+t.val) = true := by decide +kernel
theorem projection19valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (85+t.val) = true := by decide +kernel
theorem projection19valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (101+t.val) = true := by decide +kernel
theorem projection19valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (117+t.val) = true := by decide +kernel
theorem projection19valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (133+t.val) = true := by decide +kernel
theorem projection19valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (149+t.val) = true := by decide +kernel
theorem projection19valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (165+t.val) = true := by decide +kernel
theorem projection19valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (181+t.val) = true := by decide +kernel
end Smale7.C07

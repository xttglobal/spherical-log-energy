/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots79
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection79valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap79 (69+t.val) = true := by decide +kernel
theorem projection79valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap79 (85+t.val) = true := by decide +kernel
theorem projection79valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap79 (101+t.val) = true := by decide +kernel
theorem projection79valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap79 (117+t.val) = true := by decide +kernel
theorem projection79valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap79 (133+t.val) = true := by decide +kernel
theorem projection79valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap79 (149+t.val) = true := by decide +kernel
theorem projection79valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap79 (165+t.val) = true := by decide +kernel
theorem projection79valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap79 (181+t.val) = true := by decide +kernel
end Smale7.C07

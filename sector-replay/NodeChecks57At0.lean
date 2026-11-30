/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots57
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection57valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap57 (69+t.val) = true := by decide +kernel
theorem projection57valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap57 (85+t.val) = true := by decide +kernel
theorem projection57valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap57 (101+t.val) = true := by decide +kernel
theorem projection57valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap57 (117+t.val) = true := by decide +kernel
theorem projection57valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap57 (133+t.val) = true := by decide +kernel
theorem projection57valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap57 (149+t.val) = true := by decide +kernel
theorem projection57valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap57 (165+t.val) = true := by decide +kernel
theorem projection57valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap57 (181+t.val) = true := by decide +kernel
end Smale7.C07

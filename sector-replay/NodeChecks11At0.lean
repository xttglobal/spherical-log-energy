/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots11
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection11valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (69+t.val) = true := by decide +kernel
theorem projection11valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (85+t.val) = true := by decide +kernel
theorem projection11valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (101+t.val) = true := by decide +kernel
theorem projection11valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (117+t.val) = true := by decide +kernel
theorem projection11valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (133+t.val) = true := by decide +kernel
theorem projection11valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (149+t.val) = true := by decide +kernel
theorem projection11valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (165+t.val) = true := by decide +kernel
theorem projection11valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (181+t.val) = true := by decide +kernel
end Smale7.C07

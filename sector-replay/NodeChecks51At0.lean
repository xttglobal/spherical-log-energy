/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots51
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection51valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap51 (69+t.val) = true := by decide +kernel
theorem projection51valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap51 (85+t.val) = true := by decide +kernel
theorem projection51valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap51 (101+t.val) = true := by decide +kernel
theorem projection51valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap51 (117+t.val) = true := by decide +kernel
theorem projection51valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap51 (133+t.val) = true := by decide +kernel
theorem projection51valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap51 (149+t.val) = true := by decide +kernel
theorem projection51valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap51 (165+t.val) = true := by decide +kernel
theorem projection51valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap51 (181+t.val) = true := by decide +kernel
end Smale7.C07

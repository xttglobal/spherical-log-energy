/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots21
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection21valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap21 (69+t.val) = true := by decide +kernel
theorem projection21valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap21 (85+t.val) = true := by decide +kernel
theorem projection21valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap21 (101+t.val) = true := by decide +kernel
theorem projection21valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap21 (117+t.val) = true := by decide +kernel
theorem projection21valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap21 (133+t.val) = true := by decide +kernel
theorem projection21valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap21 (149+t.val) = true := by decide +kernel
theorem projection21valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap21 (165+t.val) = true := by decide +kernel
theorem projection21valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap21 (181+t.val) = true := by decide +kernel
end Smale7.C07

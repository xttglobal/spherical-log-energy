/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots44
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection44valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap44 (69+t.val) = true := by decide +kernel
theorem projection44valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap44 (85+t.val) = true := by decide +kernel
theorem projection44valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap44 (101+t.val) = true := by decide +kernel
theorem projection44valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap44 (117+t.val) = true := by decide +kernel
theorem projection44valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap44 (133+t.val) = true := by decide +kernel
theorem projection44valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap44 (149+t.val) = true := by decide +kernel
theorem projection44valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap44 (165+t.val) = true := by decide +kernel
theorem projection44valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap44 (181+t.val) = true := by decide +kernel
end Smale7.C07

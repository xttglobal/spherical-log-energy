/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots90
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection90valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (69+t.val) = true := by decide +kernel
theorem projection90valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (85+t.val) = true := by decide +kernel
theorem projection90valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (101+t.val) = true := by decide +kernel
theorem projection90valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (117+t.val) = true := by decide +kernel
theorem projection90valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (133+t.val) = true := by decide +kernel
theorem projection90valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (149+t.val) = true := by decide +kernel
theorem projection90valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (165+t.val) = true := by decide +kernel
theorem projection90valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (181+t.val) = true := by decide +kernel
end Smale7.C07

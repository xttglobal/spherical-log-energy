/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots9
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection9valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (69+t.val) = true := by decide +kernel
theorem projection9valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (85+t.val) = true := by decide +kernel
theorem projection9valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (101+t.val) = true := by decide +kernel
theorem projection9valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (117+t.val) = true := by decide +kernel
theorem projection9valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (133+t.val) = true := by decide +kernel
theorem projection9valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (149+t.val) = true := by decide +kernel
theorem projection9valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (165+t.val) = true := by decide +kernel
theorem projection9valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (181+t.val) = true := by decide +kernel
end Smale7.C07

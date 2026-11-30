/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots9
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection9valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (197+t.val) = true := by decide +kernel
theorem projection9valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (213+t.val) = true := by decide +kernel
theorem projection9valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (229+t.val) = true := by decide +kernel
theorem projection9valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (245+t.val) = true := by decide +kernel
theorem projection9valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (261+t.val) = true := by decide +kernel
theorem projection9valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (277+t.val) = true := by decide +kernel
theorem projection9valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (293+t.val) = true := by decide +kernel
theorem projection9valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (309+t.val) = true := by decide +kernel
end Smale7.C07

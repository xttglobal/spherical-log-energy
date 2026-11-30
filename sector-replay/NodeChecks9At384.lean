/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots9
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection9valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (453+t.val) = true := by decide +kernel
theorem projection9valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (469+t.val) = true := by decide +kernel
theorem projection9valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (485+t.val) = true := by decide +kernel
theorem projection9valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (501+t.val) = true := by decide +kernel
theorem projection9valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (517+t.val) = true := by decide +kernel
theorem projection9valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (533+t.val) = true := by decide +kernel
theorem projection9valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (549+t.val) = true := by decide +kernel
theorem projection9valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (565+t.val) = true := by decide +kernel
end Smale7.C07

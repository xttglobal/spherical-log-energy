/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots71
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection71valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap71 (453+t.val) = true := by decide +kernel
theorem projection71valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap71 (469+t.val) = true := by decide +kernel
theorem projection71valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap71 (485+t.val) = true := by decide +kernel
theorem projection71valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap71 (501+t.val) = true := by decide +kernel
theorem projection71valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap71 (517+t.val) = true := by decide +kernel
theorem projection71valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap71 (533+t.val) = true := by decide +kernel
theorem projection71valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap71 (549+t.val) = true := by decide +kernel
theorem projection71valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap71 (565+t.val) = true := by decide +kernel
end Smale7.C07

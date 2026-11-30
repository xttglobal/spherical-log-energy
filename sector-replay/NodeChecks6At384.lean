/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots6
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection6valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap6 (453+t.val) = true := by decide +kernel
theorem projection6valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap6 (469+t.val) = true := by decide +kernel
theorem projection6valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap6 (485+t.val) = true := by decide +kernel
theorem projection6valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap6 (501+t.val) = true := by decide +kernel
theorem projection6valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap6 (517+t.val) = true := by decide +kernel
theorem projection6valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap6 (533+t.val) = true := by decide +kernel
theorem projection6valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap6 (549+t.val) = true := by decide +kernel
theorem projection6valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap6 (565+t.val) = true := by decide +kernel
end Smale7.C07

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots35
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection35valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap35 (453+t.val) = true := by decide +kernel
theorem projection35valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap35 (469+t.val) = true := by decide +kernel
theorem projection35valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap35 (485+t.val) = true := by decide +kernel
theorem projection35valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap35 (501+t.val) = true := by decide +kernel
theorem projection35valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap35 (517+t.val) = true := by decide +kernel
theorem projection35valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap35 (533+t.val) = true := by decide +kernel
theorem projection35valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap35 (549+t.val) = true := by decide +kernel
theorem projection35valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap35 (565+t.val) = true := by decide +kernel
end Smale7.C07

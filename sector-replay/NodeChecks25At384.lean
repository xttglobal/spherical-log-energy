/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots25
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection25valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap25 (453+t.val) = true := by decide +kernel
theorem projection25valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap25 (469+t.val) = true := by decide +kernel
theorem projection25valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap25 (485+t.val) = true := by decide +kernel
theorem projection25valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap25 (501+t.val) = true := by decide +kernel
theorem projection25valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap25 (517+t.val) = true := by decide +kernel
theorem projection25valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap25 (533+t.val) = true := by decide +kernel
theorem projection25valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap25 (549+t.val) = true := by decide +kernel
theorem projection25valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap25 (565+t.val) = true := by decide +kernel
end Smale7.C07

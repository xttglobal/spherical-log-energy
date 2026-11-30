/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots48
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection48valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (453+t.val) = true := by decide +kernel
theorem projection48valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (469+t.val) = true := by decide +kernel
theorem projection48valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (485+t.val) = true := by decide +kernel
theorem projection48valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (501+t.val) = true := by decide +kernel
theorem projection48valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (517+t.val) = true := by decide +kernel
theorem projection48valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (533+t.val) = true := by decide +kernel
theorem projection48valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (549+t.val) = true := by decide +kernel
theorem projection48valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (565+t.val) = true := by decide +kernel
end Smale7.C07

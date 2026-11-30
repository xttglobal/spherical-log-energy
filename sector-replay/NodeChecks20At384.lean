/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots20
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection20valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap20 (453+t.val) = true := by decide +kernel
theorem projection20valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap20 (469+t.val) = true := by decide +kernel
theorem projection20valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap20 (485+t.val) = true := by decide +kernel
theorem projection20valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap20 (501+t.val) = true := by decide +kernel
theorem projection20valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap20 (517+t.val) = true := by decide +kernel
theorem projection20valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap20 (533+t.val) = true := by decide +kernel
theorem projection20valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap20 (549+t.val) = true := by decide +kernel
theorem projection20valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap20 (565+t.val) = true := by decide +kernel
end Smale7.C07

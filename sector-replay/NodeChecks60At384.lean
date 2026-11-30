/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots60
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection60valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (453+t.val) = true := by decide +kernel
theorem projection60valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (469+t.val) = true := by decide +kernel
theorem projection60valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (485+t.val) = true := by decide +kernel
theorem projection60valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (501+t.val) = true := by decide +kernel
theorem projection60valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (517+t.val) = true := by decide +kernel
theorem projection60valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (533+t.val) = true := by decide +kernel
theorem projection60valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (549+t.val) = true := by decide +kernel
theorem projection60valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (565+t.val) = true := by decide +kernel
end Smale7.C07

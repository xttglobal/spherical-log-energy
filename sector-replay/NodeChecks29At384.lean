/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots29
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection29valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap29 (453+t.val) = true := by decide +kernel
theorem projection29valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap29 (469+t.val) = true := by decide +kernel
theorem projection29valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap29 (485+t.val) = true := by decide +kernel
theorem projection29valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap29 (501+t.val) = true := by decide +kernel
theorem projection29valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap29 (517+t.val) = true := by decide +kernel
theorem projection29valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap29 (533+t.val) = true := by decide +kernel
theorem projection29valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap29 (549+t.val) = true := by decide +kernel
theorem projection29valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap29 (565+t.val) = true := by decide +kernel
end Smale7.C07

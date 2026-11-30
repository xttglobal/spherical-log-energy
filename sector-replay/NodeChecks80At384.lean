/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots80
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection80valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (453+t.val) = true := by decide +kernel
theorem projection80valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (469+t.val) = true := by decide +kernel
theorem projection80valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (485+t.val) = true := by decide +kernel
theorem projection80valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (501+t.val) = true := by decide +kernel
theorem projection80valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (517+t.val) = true := by decide +kernel
theorem projection80valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (533+t.val) = true := by decide +kernel
theorem projection80valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (549+t.val) = true := by decide +kernel
theorem projection80valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (565+t.val) = true := by decide +kernel
end Smale7.C07

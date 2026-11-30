/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots62
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection62valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap62 (453+t.val) = true := by decide +kernel
theorem projection62valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap62 (469+t.val) = true := by decide +kernel
theorem projection62valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap62 (485+t.val) = true := by decide +kernel
theorem projection62valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap62 (501+t.val) = true := by decide +kernel
theorem projection62valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap62 (517+t.val) = true := by decide +kernel
theorem projection62valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap62 (533+t.val) = true := by decide +kernel
theorem projection62valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap62 (549+t.val) = true := by decide +kernel
theorem projection62valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap62 (565+t.val) = true := by decide +kernel
end Smale7.C07

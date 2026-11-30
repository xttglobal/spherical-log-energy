/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots16
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection16valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (453+t.val) = true := by decide +kernel
theorem projection16valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (469+t.val) = true := by decide +kernel
theorem projection16valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (485+t.val) = true := by decide +kernel
theorem projection16valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (501+t.val) = true := by decide +kernel
theorem projection16valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (517+t.val) = true := by decide +kernel
theorem projection16valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (533+t.val) = true := by decide +kernel
theorem projection16valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (549+t.val) = true := by decide +kernel
theorem projection16valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (565+t.val) = true := by decide +kernel
end Smale7.C07

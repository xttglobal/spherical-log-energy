/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots92
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection92valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (453+t.val) = true := by decide +kernel
theorem projection92valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (469+t.val) = true := by decide +kernel
theorem projection92valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (485+t.val) = true := by decide +kernel
theorem projection92valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (501+t.val) = true := by decide +kernel
theorem projection92valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (517+t.val) = true := by decide +kernel
theorem projection92valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (533+t.val) = true := by decide +kernel
theorem projection92valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (549+t.val) = true := by decide +kernel
theorem projection92valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (565+t.val) = true := by decide +kernel
end Smale7.C07

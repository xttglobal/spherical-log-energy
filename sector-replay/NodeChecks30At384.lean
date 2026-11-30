/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots30
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection30valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (453+t.val) = true := by decide +kernel
theorem projection30valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (469+t.val) = true := by decide +kernel
theorem projection30valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (485+t.val) = true := by decide +kernel
theorem projection30valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (501+t.val) = true := by decide +kernel
theorem projection30valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (517+t.val) = true := by decide +kernel
theorem projection30valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (533+t.val) = true := by decide +kernel
theorem projection30valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (549+t.val) = true := by decide +kernel
theorem projection30valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (565+t.val) = true := by decide +kernel
end Smale7.C07

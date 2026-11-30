/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots11
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection11valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (453+t.val) = true := by decide +kernel
theorem projection11valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (469+t.val) = true := by decide +kernel
theorem projection11valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (485+t.val) = true := by decide +kernel
theorem projection11valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (501+t.val) = true := by decide +kernel
theorem projection11valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (517+t.val) = true := by decide +kernel
theorem projection11valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (533+t.val) = true := by decide +kernel
theorem projection11valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (549+t.val) = true := by decide +kernel
theorem projection11valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (565+t.val) = true := by decide +kernel
end Smale7.C07

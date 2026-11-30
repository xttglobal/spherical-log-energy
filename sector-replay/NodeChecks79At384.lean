/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots79
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection79valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap79 (453+t.val) = true := by decide +kernel
theorem projection79valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap79 (469+t.val) = true := by decide +kernel
theorem projection79valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap79 (485+t.val) = true := by decide +kernel
theorem projection79valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap79 (501+t.val) = true := by decide +kernel
theorem projection79valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap79 (517+t.val) = true := by decide +kernel
theorem projection79valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap79 (533+t.val) = true := by decide +kernel
theorem projection79valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap79 (549+t.val) = true := by decide +kernel
theorem projection79valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap79 (565+t.val) = true := by decide +kernel
end Smale7.C07

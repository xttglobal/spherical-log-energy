/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots28
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection28valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap28 (453+t.val) = true := by decide +kernel
theorem projection28valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap28 (469+t.val) = true := by decide +kernel
theorem projection28valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap28 (485+t.val) = true := by decide +kernel
theorem projection28valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap28 (501+t.val) = true := by decide +kernel
theorem projection28valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap28 (517+t.val) = true := by decide +kernel
theorem projection28valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap28 (533+t.val) = true := by decide +kernel
theorem projection28valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap28 (549+t.val) = true := by decide +kernel
theorem projection28valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap28 (565+t.val) = true := by decide +kernel
end Smale7.C07

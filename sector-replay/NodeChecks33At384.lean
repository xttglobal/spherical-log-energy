/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots33
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection33valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap33 (453+t.val) = true := by decide +kernel
theorem projection33valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap33 (469+t.val) = true := by decide +kernel
theorem projection33valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap33 (485+t.val) = true := by decide +kernel
theorem projection33valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap33 (501+t.val) = true := by decide +kernel
theorem projection33valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap33 (517+t.val) = true := by decide +kernel
theorem projection33valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap33 (533+t.val) = true := by decide +kernel
theorem projection33valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap33 (549+t.val) = true := by decide +kernel
theorem projection33valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap33 (565+t.val) = true := by decide +kernel
end Smale7.C07

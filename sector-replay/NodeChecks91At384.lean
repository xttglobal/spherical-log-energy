/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots91
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection91valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap91 (453+t.val) = true := by decide +kernel
theorem projection91valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap91 (469+t.val) = true := by decide +kernel
theorem projection91valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap91 (485+t.val) = true := by decide +kernel
theorem projection91valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap91 (501+t.val) = true := by decide +kernel
theorem projection91valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap91 (517+t.val) = true := by decide +kernel
theorem projection91valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap91 (533+t.val) = true := by decide +kernel
theorem projection91valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap91 (549+t.val) = true := by decide +kernel
theorem projection91valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap91 (565+t.val) = true := by decide +kernel
end Smale7.C07

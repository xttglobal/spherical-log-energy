/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots76
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection76valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap76 (453+t.val) = true := by decide +kernel
theorem projection76valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap76 (469+t.val) = true := by decide +kernel
theorem projection76valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap76 (485+t.val) = true := by decide +kernel
theorem projection76valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap76 (501+t.val) = true := by decide +kernel
theorem projection76valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap76 (517+t.val) = true := by decide +kernel
theorem projection76valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap76 (533+t.val) = true := by decide +kernel
theorem projection76valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap76 (549+t.val) = true := by decide +kernel
theorem projection76valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap76 (565+t.val) = true := by decide +kernel
end Smale7.C07

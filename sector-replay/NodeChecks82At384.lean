/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots82
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection82valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (453+t.val) = true := by decide +kernel
theorem projection82valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (469+t.val) = true := by decide +kernel
theorem projection82valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (485+t.val) = true := by decide +kernel
theorem projection82valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (501+t.val) = true := by decide +kernel
theorem projection82valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (517+t.val) = true := by decide +kernel
theorem projection82valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (533+t.val) = true := by decide +kernel
theorem projection82valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (549+t.val) = true := by decide +kernel
theorem projection82valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (565+t.val) = true := by decide +kernel
end Smale7.C07

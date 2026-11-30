/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots75
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection75valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (453+t.val) = true := by decide +kernel
theorem projection75valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (469+t.val) = true := by decide +kernel
theorem projection75valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (485+t.val) = true := by decide +kernel
theorem projection75valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (501+t.val) = true := by decide +kernel
theorem projection75valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (517+t.val) = true := by decide +kernel
theorem projection75valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (533+t.val) = true := by decide +kernel
theorem projection75valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (549+t.val) = true := by decide +kernel
theorem projection75valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (565+t.val) = true := by decide +kernel
end Smale7.C07

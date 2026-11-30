/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots31
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection31valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap31 (453+t.val) = true := by decide +kernel
theorem projection31valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap31 (469+t.val) = true := by decide +kernel
theorem projection31valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap31 (485+t.val) = true := by decide +kernel
theorem projection31valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap31 (501+t.val) = true := by decide +kernel
theorem projection31valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap31 (517+t.val) = true := by decide +kernel
theorem projection31valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap31 (533+t.val) = true := by decide +kernel
theorem projection31valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap31 (549+t.val) = true := by decide +kernel
theorem projection31valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap31 (565+t.val) = true := by decide +kernel
end Smale7.C07

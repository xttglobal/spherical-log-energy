/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots78
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection78valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap78 (453+t.val) = true := by decide +kernel
theorem projection78valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap78 (469+t.val) = true := by decide +kernel
theorem projection78valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap78 (485+t.val) = true := by decide +kernel
theorem projection78valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap78 (501+t.val) = true := by decide +kernel
theorem projection78valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap78 (517+t.val) = true := by decide +kernel
theorem projection78valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap78 (533+t.val) = true := by decide +kernel
theorem projection78valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap78 (549+t.val) = true := by decide +kernel
theorem projection78valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap78 (565+t.val) = true := by decide +kernel
end Smale7.C07

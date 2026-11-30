/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots72
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection72valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (453+t.val) = true := by decide +kernel
theorem projection72valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (469+t.val) = true := by decide +kernel
theorem projection72valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (485+t.val) = true := by decide +kernel
theorem projection72valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (501+t.val) = true := by decide +kernel
theorem projection72valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (517+t.val) = true := by decide +kernel
theorem projection72valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (533+t.val) = true := by decide +kernel
theorem projection72valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (549+t.val) = true := by decide +kernel
theorem projection72valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (565+t.val) = true := by decide +kernel
end Smale7.C07

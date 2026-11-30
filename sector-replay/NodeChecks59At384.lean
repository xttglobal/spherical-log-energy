/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots59
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection59valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap59 (453+t.val) = true := by decide +kernel
theorem projection59valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap59 (469+t.val) = true := by decide +kernel
theorem projection59valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap59 (485+t.val) = true := by decide +kernel
theorem projection59valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap59 (501+t.val) = true := by decide +kernel
theorem projection59valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap59 (517+t.val) = true := by decide +kernel
theorem projection59valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap59 (533+t.val) = true := by decide +kernel
theorem projection59valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap59 (549+t.val) = true := by decide +kernel
theorem projection59valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap59 (565+t.val) = true := by decide +kernel
end Smale7.C07

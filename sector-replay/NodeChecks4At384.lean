/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots4
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection4valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap4 (453+t.val) = true := by decide +kernel
theorem projection4valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap4 (469+t.val) = true := by decide +kernel
theorem projection4valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap4 (485+t.val) = true := by decide +kernel
theorem projection4valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap4 (501+t.val) = true := by decide +kernel
theorem projection4valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap4 (517+t.val) = true := by decide +kernel
theorem projection4valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap4 (533+t.val) = true := by decide +kernel
theorem projection4valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap4 (549+t.val) = true := by decide +kernel
theorem projection4valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap4 (565+t.val) = true := by decide +kernel
end Smale7.C07

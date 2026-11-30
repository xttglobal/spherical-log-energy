/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots56
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection56valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap56 (453+t.val) = true := by decide +kernel
theorem projection56valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap56 (469+t.val) = true := by decide +kernel
theorem projection56valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap56 (485+t.val) = true := by decide +kernel
theorem projection56valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap56 (501+t.val) = true := by decide +kernel
theorem projection56valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap56 (517+t.val) = true := by decide +kernel
theorem projection56valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap56 (533+t.val) = true := by decide +kernel
theorem projection56valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap56 (549+t.val) = true := by decide +kernel
theorem projection56valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap56 (565+t.val) = true := by decide +kernel
end Smale7.C07

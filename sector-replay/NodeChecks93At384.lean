/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots93
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection93valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (453+t.val) = true := by decide +kernel
theorem projection93valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (469+t.val) = true := by decide +kernel
theorem projection93valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (485+t.val) = true := by decide +kernel
theorem projection93valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (501+t.val) = true := by decide +kernel
theorem projection93valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (517+t.val) = true := by decide +kernel
theorem projection93valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (533+t.val) = true := by decide +kernel
theorem projection93valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (549+t.val) = true := by decide +kernel
theorem projection93valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (565+t.val) = true := by decide +kernel
end Smale7.C07

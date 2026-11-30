/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots85
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection85valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (453+t.val) = true := by decide +kernel
theorem projection85valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (469+t.val) = true := by decide +kernel
theorem projection85valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (485+t.val) = true := by decide +kernel
theorem projection85valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (501+t.val) = true := by decide +kernel
theorem projection85valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (517+t.val) = true := by decide +kernel
theorem projection85valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (533+t.val) = true := by decide +kernel
theorem projection85valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (549+t.val) = true := by decide +kernel
theorem projection85valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (565+t.val) = true := by decide +kernel
end Smale7.C07

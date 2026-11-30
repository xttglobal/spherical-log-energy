/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots44
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection44valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap44 (453+t.val) = true := by decide +kernel
theorem projection44valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap44 (469+t.val) = true := by decide +kernel
theorem projection44valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap44 (485+t.val) = true := by decide +kernel
theorem projection44valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap44 (501+t.val) = true := by decide +kernel
theorem projection44valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap44 (517+t.val) = true := by decide +kernel
theorem projection44valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap44 (533+t.val) = true := by decide +kernel
theorem projection44valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap44 (549+t.val) = true := by decide +kernel
theorem projection44valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap44 (565+t.val) = true := by decide +kernel
end Smale7.C07

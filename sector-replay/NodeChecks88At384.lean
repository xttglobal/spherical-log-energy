/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots88
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection88valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap88 (453+t.val) = true := by decide +kernel
theorem projection88valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap88 (469+t.val) = true := by decide +kernel
theorem projection88valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap88 (485+t.val) = true := by decide +kernel
theorem projection88valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap88 (501+t.val) = true := by decide +kernel
theorem projection88valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap88 (517+t.val) = true := by decide +kernel
theorem projection88valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap88 (533+t.val) = true := by decide +kernel
theorem projection88valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap88 (549+t.val) = true := by decide +kernel
theorem projection88valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap88 (565+t.val) = true := by decide +kernel
end Smale7.C07

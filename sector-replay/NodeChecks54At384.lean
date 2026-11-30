/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots54
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection54valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap54 (453+t.val) = true := by decide +kernel
theorem projection54valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap54 (469+t.val) = true := by decide +kernel
theorem projection54valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap54 (485+t.val) = true := by decide +kernel
theorem projection54valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap54 (501+t.val) = true := by decide +kernel
theorem projection54valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap54 (517+t.val) = true := by decide +kernel
theorem projection54valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap54 (533+t.val) = true := by decide +kernel
theorem projection54valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap54 (549+t.val) = true := by decide +kernel
theorem projection54valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap54 (565+t.val) = true := by decide +kernel
end Smale7.C07

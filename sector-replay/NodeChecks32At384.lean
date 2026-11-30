/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots32
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection32valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (453+t.val) = true := by decide +kernel
theorem projection32valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (469+t.val) = true := by decide +kernel
theorem projection32valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (485+t.val) = true := by decide +kernel
theorem projection32valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (501+t.val) = true := by decide +kernel
theorem projection32valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (517+t.val) = true := by decide +kernel
theorem projection32valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (533+t.val) = true := by decide +kernel
theorem projection32valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (549+t.val) = true := by decide +kernel
theorem projection32valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (565+t.val) = true := by decide +kernel
end Smale7.C07

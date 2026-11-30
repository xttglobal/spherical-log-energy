/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots40
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection40valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (453+t.val) = true := by decide +kernel
theorem projection40valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (469+t.val) = true := by decide +kernel
theorem projection40valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (485+t.val) = true := by decide +kernel
theorem projection40valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (501+t.val) = true := by decide +kernel
theorem projection40valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (517+t.val) = true := by decide +kernel
theorem projection40valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (533+t.val) = true := by decide +kernel
theorem projection40valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (549+t.val) = true := by decide +kernel
theorem projection40valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (565+t.val) = true := by decide +kernel
end Smale7.C07

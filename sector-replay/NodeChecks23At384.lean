/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots23
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection23valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap23 (453+t.val) = true := by decide +kernel
theorem projection23valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap23 (469+t.val) = true := by decide +kernel
theorem projection23valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap23 (485+t.val) = true := by decide +kernel
theorem projection23valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap23 (501+t.val) = true := by decide +kernel
theorem projection23valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap23 (517+t.val) = true := by decide +kernel
theorem projection23valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap23 (533+t.val) = true := by decide +kernel
theorem projection23valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap23 (549+t.val) = true := by decide +kernel
theorem projection23valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap23 (565+t.val) = true := by decide +kernel
end Smale7.C07

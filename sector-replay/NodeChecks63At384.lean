/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots63
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection63valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (453+t.val) = true := by decide +kernel
theorem projection63valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (469+t.val) = true := by decide +kernel
theorem projection63valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (485+t.val) = true := by decide +kernel
theorem projection63valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (501+t.val) = true := by decide +kernel
theorem projection63valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (517+t.val) = true := by decide +kernel
theorem projection63valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (533+t.val) = true := by decide +kernel
theorem projection63valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (549+t.val) = true := by decide +kernel
theorem projection63valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (565+t.val) = true := by decide +kernel
end Smale7.C07

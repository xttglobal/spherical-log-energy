/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots13
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection13valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (453+t.val) = true := by decide +kernel
theorem projection13valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (469+t.val) = true := by decide +kernel
theorem projection13valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (485+t.val) = true := by decide +kernel
theorem projection13valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (501+t.val) = true := by decide +kernel
theorem projection13valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (517+t.val) = true := by decide +kernel
theorem projection13valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (533+t.val) = true := by decide +kernel
theorem projection13valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (549+t.val) = true := by decide +kernel
theorem projection13valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (565+t.val) = true := by decide +kernel
end Smale7.C07

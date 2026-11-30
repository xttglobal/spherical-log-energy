/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots9
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection9valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (581+t.val) = true := by decide +kernel
theorem projection9valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (597+t.val) = true := by decide +kernel
theorem projection9valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (613+t.val) = true := by decide +kernel
theorem projection9valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (629+t.val) = true := by decide +kernel
theorem projection9valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (645+t.val) = true := by decide +kernel
theorem projection9valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (661+t.val) = true := by decide +kernel
theorem projection9valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (677+t.val) = true := by decide +kernel
theorem projection9valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (693+t.val) = true := by decide +kernel
end Smale7.C07
